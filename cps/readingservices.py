#!/usr/bin/env python
# -*- coding: utf-8 -*-

#  This file is part of the Calibre-Web (https://github.com/janeczku/calibre-web)
#    Copyright (C) 2026 OzzieIsaacs
#
#  This program is free software: you can redistribute it and/or modify
#  it under the terms of the GNU General Public License as published by
#  the Free Software Foundation, either version 3 of the License, or
#  (at your option) any later version.
#
#  This program is distributed in the hope that it will be useful,
#  but WITHOUT ANY WARRANTY; without even the implied warranty of
#  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
#  GNU General Public License for more details.
#
#  You should have received a copy of the GNU General Public License
#  along with this program. If not, see <http://www.gnu.org/licenses/>.

"""
Kobo Reading Services API (sync of bookmarks/highlights/notes).

Kobo devices sync annotations over a channel separate from the store sync API
implemented in kobo.py: the "reading services" API. The device learns its host
from the reading_services_host entry of the /v1/initialization resources, which
HandleInitRequest points at this server, so annotations made on the device are
uploaded here during the normal sync and stored in the Calibre database's
annotations table.

The endpoints live at the server root, as the device builds them from the
configured host:
  GET|PATCH /api/v3/content/<entitlement_id>/annotations
  POST      /api/v3/content/checkforchanges
  GET       /api/UserStorage/Metadata

Safety rules (learned from the Calibre-Web-NextGen project and upstream issue
janeczku/calibre-web#2610):
* checkforchanges must never report one of our own books as changed, otherwise
  the device downloads the (empty) server-side annotation set and deletes its
  local highlights. Every content id resolving to a book in this library is
  suppressed from the answer.
* A PATCH must never be acknowledged unless the annotations were actually
  stored. Failures answer 401/503 so the device retries instead of forgetting
  the upload.
* A GET for one of our books always returns a full 200 response. A bodyless
  reply (e.g. a 304 answering a conditional request) is interpreted by the
  device as "no annotations" and empties the book's annotations on the device.
"""

import json
import re
from datetime import datetime, timezone
from functools import wraps
from unicodedata import normalize

import requests
from flask import Blueprint, request, make_response, jsonify
from sqlalchemy import text
from sqlalchemy.sql.expression import func
from werkzeug.datastructures import Headers

from . import config, logger, calibre_db, db, csrf
from .cw_login import current_user

log = logger.create()

readingservices_api_v3 = Blueprint("readingservices_api_v3", __name__, url_prefix="/api/v3")
readingservices_userstorage = Blueprint("readingservices_userstorage", __name__,
                                        url_prefix="/api/UserStorage")

KOBO_READING_SERVICES_URL = "https://readingservices.kobo.com"

CONNECTION_SPECIFIC_HEADERS = [
    "connection",
    "content-encoding",
    "content-length",
    "transfer-encoding",
]

# Returned when the ownership lookup itself failed (e.g. database error), as
# opposed to None, which means the book provably isn't in this library
OWNERSHIP_UNKNOWN = object()

# Exact DDL Calibre itself uses, for libraries predating the annotations table.
# The Calibre library database is attached to the connection as schema "calibre"
ANNOTATIONS_DDL = """
CREATE TABLE calibre.annotations ( id INTEGER PRIMARY KEY,
    book INTEGER NOT NULL,
    format TEXT NOT NULL COLLATE NOCASE,
    user_type TEXT NOT NULL,
    user TEXT NOT NULL,
    timestamp REAL NOT NULL,
    annot_id TEXT NOT NULL,
    annot_type TEXT NOT NULL,
    annot_data TEXT NOT NULL,
    searchable_text TEXT NOT NULL DEFAULT "",
    UNIQUE(book, user_type, user, format, annot_type, annot_id)
)"""
ANNOTATIONS_INDEX_DDL = "CREATE INDEX calibre.annot_idx ON annotations (book)"
ANNOTATIONS_DIRTIED_DDL = """
CREATE TABLE calibre.annotations_dirtied(id INTEGER PRIMARY KEY,
    book INTEGER NOT NULL,
    UNIQUE(book)
)"""

# Kobo devices send the highlight color as a wire hex value. Mapping of the
# current firmware palette to Calibre's builtin highlight colors
KOBO_COLOR_TO_BUILTIN = {
    "#f6f3b3": "yellow",
    "#e8afcf": "red",   # Kobo "pink"; Calibre's builtin "red" is the same pink
    "#b2e1e8": "blue",
    "#c6e09e": "green",
}

_KOBO_TS_RE = re.compile(
    r"^\s*(\d{4}-\d{2}-\d{2})[T ](\d{2}:\d{2}:\d{2})(?:\.(\d+))?\s*(Z|z|[+-]\d{2}:?\d{2})?\s*$")

_annotations_tables_checked = False


def _is_annotation_path(path):
    parts = [part.casefold() for part in path.split("/") if part]
    return len(parts) == 5 and parts[:3] == ["api", "v3", "content"] and parts[-1] == "annotations"


def _is_check_for_changes_path(path):
    parts = [part.casefold() for part in path.split("/") if part]
    return parts == ["api", "v3", "content", "checkforchanges"]


def _empty_annotations_response():
    return jsonify({"annotations": [], "nextPageOffsetToken": None})


def _make_request_to_reading_services(data=None):
    outgoing_headers = Headers(request.headers)
    outgoing_headers.remove("Host")
    # Our session cookie means nothing to Kobo
    outgoing_headers.pop("Cookie", None)
    if data is not None:
        # requests must recalculate this for a filtered request body
        outgoing_headers.pop("Content-Length", None)
    url = KOBO_READING_SERVICES_URL + request.path
    if request.query_string:
        url += "?" + request.query_string.decode('utf-8')
    log.debug("Proxying %s request to Kobo reading services: %s", request.method, request.path)
    return requests.request(
        method=request.method,
        url=url,
        headers=outgoing_headers,
        data=request.get_data() if data is None else data,
        allow_redirects=False,
        timeout=(2, 10)
    )


def _proxy_to_kobo_reading_services(data=None):
    try:
        store_response = _make_request_to_reading_services(data)
        response_headers = store_response.headers
        for header_key in CONNECTION_SPECIFIC_HEADERS:
            response_headers.pop(header_key, None)
        return make_response(store_response.content, store_response.status_code, response_headers.items())
    except Exception as e:
        log.error("Failed to receive or parse response from Kobo's reading services: {}".format(e))
        if _is_annotation_path(request.path) and request.method == "GET":
            return _empty_annotations_response()
        return make_response(jsonify({}))


def requires_reading_services_auth(f):
    """Auth gate for the reading services endpoints.

    Authentication uses the Flask session cookie the device picked up from the
    /kobo/<auth_token>/ handshake at the start of the sync. Without a session,
    a PATCH is refused (so the device re-authenticates and retries instead of
    dropping the upload), checkforchanges still runs its ownership containment,
    and anything else is proxied to Kobo or answered empty.
    """
    @wraps(f)
    def decorated_function(*args, **kwargs):
        if not config.config_kobo_sync:
            # Kobo sync was disabled after server start
            if config.config_kobo_proxy:
                return _proxy_to_kobo_reading_services()
            return make_response(jsonify({}))
        if current_user.is_authenticated:
            return f(*args, **kwargs)
        if request.method == "PATCH" and _is_annotation_path(request.path):
            log.warning("Refusing unauthenticated annotation PATCH so the device can retry")
            return make_response(jsonify({"error": "Authentication required"}), 401)
        if _is_check_for_changes_path(request.path):
            return f(*args, **kwargs)
        if config.config_kobo_proxy:
            return _proxy_to_kobo_reading_services()
        if _is_annotation_path(request.path):
            return _empty_annotations_response()
        return make_response(jsonify({}))
    return decorated_function


def resolve_entitlement_ownership(entitlement_id):
    """Tri-state ownership: the db.Books row, None (not ours), OWNERSHIP_UNKNOWN."""
    try:
        book = calibre_db.get_book_by_uuid(entitlement_id, allow_show_archived=True)
        if book is None:
            # Representation drift (case, braces) fails in the safe direction:
            # it can only widen the set classified as owned
            normalized_id = entitlement_id.strip().strip("{}").strip().lower()
            if normalized_id != entitlement_id:
                book = (calibre_db.session.query(db.Books)
                        .filter(func.lower(db.Books.uuid) == normalized_id)
                        .filter(calibre_db.common_filters(allow_show_archived=True))
                        .first())
        return book
    except Exception:
        log.exception("Could not determine ownership of Kobo entitlement %s", entitlement_id)
        return OWNERSHIP_UNKNOWN


def _parse_kobo_timestamp(value):
    """Parse Kobo's timestamps ('...T..:..:..[.fffffff][Z]') to an aware UTC datetime."""
    if not isinstance(value, str):
        return None
    match = _KOBO_TS_RE.match(value)
    if not match:
        return None
    fraction = (match.group(3) or "")[:6].ljust(6, "0")
    tz = match.group(4) or "Z"
    if tz in ("Z", "z"):
        tz = "+00:00"
    elif len(tz) == 5:  # +0200 -> +02:00
        tz = tz[:3] + ":" + tz[3:]
    try:
        parsed = datetime.fromisoformat("{}T{}.{}".format(match.group(1), match.group(2), fraction) + tz)
    except ValueError:
        return None
    return parsed.astimezone(timezone.utc)


def _calibre_style(wire_color):
    """Map a Kobo wire color to a Calibre highlight style, preserving unknown hex colors."""
    if not isinstance(wire_color, str) or not wire_color.strip():
        return None
    color = wire_color.strip()
    builtin = KOBO_COLOR_TO_BUILTIN.get(color.lower())
    if builtin:
        return {"kind": "color", "type": "builtin", "which": builtin}
    if re.match(r"^#[0-9a-fA-F]{6}$", color):
        return {"kind": "color", "type": "custom", "friendly_name": color.lower(),
                "custom": {"light": color.lower(), "dark": color.lower()}}
    return None


def _calibre_annotation_row(book, annot, book_format, user_name):
    """Convert one Kobo annotation to a row of Calibre's annotations table (None if unusable)."""
    if not isinstance(annot, dict):
        return None
    annot_id = annot.get("id")
    if not isinstance(annot_id, str) or not annot_id:
        log.warning("Skipping Kobo annotation without id for book %s", book.id)
        return None
    highlighted_text = annot.get("highlightedText")
    note_text = annot.get("noteText")
    if not highlighted_text and not note_text:
        # Dog-ears and empty entries carry no content worth storing in Calibre
        return None
    timestamp = _parse_kobo_timestamp(annot.get("clientLastModifiedUtc")) or datetime.now(timezone.utc)
    annot_data = {
        "type": "highlight",
        "uuid": annot_id,
        "highlighted_text": highlighted_text or "",
        "timestamp": timestamp.strftime("%Y-%m-%dT%H:%M:%S.%fZ"),
    }
    if note_text:
        annot_data["notes"] = note_text
    location = annot.get("location")
    span = location.get("span") if isinstance(location, dict) else None
    if isinstance(span, dict):
        if span.get("chapterFilename"):
            annot_data["spine_name"] = span["chapterFilename"]
        if span.get("chapterTitle"):
            annot_data["toc_family_titles"] = [span["chapterTitle"]]
    style = _calibre_style(annot.get("highlightColor"))
    if style:
        annot_data["style"] = style
    # Keep the original Kobo addressing and color so the GET endpoint can
    # answer the device losslessly from what we stored
    annot_data["kobo"] = {
        "type": annot.get("type"),
        "highlightColor": annot.get("highlightColor"),
        "location": location,
    }
    searchable_text = annot_data["highlighted_text"]
    if note_text:
        searchable_text += "\n\x1f\n" + note_text
    row = db.Annotations()
    row.book = book.id
    row.format = book_format
    row.user_type = "local"
    row.user = user_name
    row.timestamp = timestamp.timestamp()
    row.annot_id = annot_id
    row.annot_type = "highlight"
    row.annot_data = json.dumps(annot_data)
    row.searchable_text = normalize("NFKC", searchable_text)
    return row


def _ensure_annotations_tables():
    """Create Calibre's annotations tables if the library predates them."""
    global _annotations_tables_checked
    if _annotations_tables_checked:
        return True
    try:
        existing = {row[0] for row in calibre_db.session.execute(
            text("SELECT name FROM calibre.sqlite_master WHERE type='table'"))}
        if "annotations" not in existing:
            calibre_db.session.execute(text(ANNOTATIONS_DDL))
            calibre_db.session.execute(text(ANNOTATIONS_INDEX_DDL))
        if "annotations_dirtied" not in existing:
            calibre_db.session.execute(text(ANNOTATIONS_DIRTIED_DDL))
        calibre_db.session.commit()
        _annotations_tables_checked = True
        return True
    except Exception:
        calibre_db.session.rollback()
        log.exception("Could not ensure the annotations tables exist in the Calibre database")
        return False


def _store_annotations(book, updated, deleted, user_name):
    """Upsert and delete annotations in the Calibre database. Raises on failure."""
    formats = [data.format for data in book.data]
    book_format = "KEPUB" if "KEPUB" in formats else "EPUB"
    stored_ids = []
    for annot in updated:
        row = _calibre_annotation_row(book, annot, book_format, user_name)
        if row is None:
            continue
        existing = (calibre_db.session.query(db.Annotations)
                    .filter(db.Annotations.book == row.book,
                            db.Annotations.user_type == row.user_type,
                            db.Annotations.user == row.user,
                            db.Annotations.format == row.format,
                            db.Annotations.annot_type == row.annot_type,
                            db.Annotations.annot_id == row.annot_id)
                    .one_or_none())
        if existing:
            existing.timestamp = row.timestamp
            existing.annot_data = row.annot_data
            existing.searchable_text = row.searchable_text
        else:
            calibre_db.session.add(row)
        stored_ids.append(row.annot_id)
    if deleted:
        (calibre_db.session.query(db.Annotations)
         .filter(db.Annotations.book == book.id,
                 db.Annotations.user_type == "local",
                 db.Annotations.user == user_name,
                 db.Annotations.annot_id.in_(deleted))
         .delete(synchronize_session=False))
    if (stored_ids or deleted) and not calibre_db.session.query(db.Annotations_Dirtied) \
            .filter(db.Annotations_Dirtied.book == book.id).one_or_none():
        # Marks the book so Calibre re-indexes the annotations FTS on next open
        calibre_db.session.add(db.Annotations_Dirtied(book.id))
    calibre_db.session.commit()
    return stored_ids


def _kobo_timestamp_string(timestamp):
    dt = datetime.fromtimestamp(timestamp, timezone.utc)
    return dt.strftime("%Y-%m-%dT%H:%M:%S") + ".{:07d}Z".format(dt.microsecond * 10)


def _kobo_annotation_from_row(row):
    """Render a stored annotations row back into the Kobo wire format."""
    try:
        annot_data = json.loads(row.annot_data)
    except (TypeError, ValueError):
        return None
    if annot_data.get("removed"):
        return None
    kobo_data = annot_data.get("kobo") or {}
    annot = {
        "attachments": {},
        "clientLastModifiedUtc": _kobo_timestamp_string(row.timestamp),
        "context": "",
        "highlightedText": annot_data.get("highlighted_text") or "",
        "id": row.annot_id,
        "location": kobo_data.get("location") or {},
        "type": kobo_data.get("type") or ("note" if annot_data.get("notes") else "highlight"),
    }
    if annot_data.get("notes"):
        annot["noteText"] = annot_data["notes"]
    if kobo_data.get("highlightColor"):
        annot["highlightColor"] = kobo_data["highlightColor"]
    return annot


@csrf.exempt
@readingservices_api_v3.route("/content/<entitlement_id>/annotations", methods=["GET", "PATCH"])
@requires_reading_services_auth
def handle_annotations(entitlement_id):
    book = resolve_entitlement_ownership(entitlement_id)
    if book is OWNERSHIP_UNKNOWN:
        # We cannot prove the book isn't ours, so don't pretend success either way
        return make_response(jsonify({"error": "Annotation storage temporarily unavailable"}), 503)
    if book is None:
        # Not one of our books (e.g. a Kobo store purchase when proxying is on)
        log.debug("Annotation request for unknown book %s", entitlement_id)
        if config.config_kobo_proxy:
            return _proxy_to_kobo_reading_services()
        if request.method == "GET":
            return _empty_annotations_response()
        return make_response("", 204)

    if request.method == "GET":
        # Always answer with the complete stored set: a bodyless reply makes
        # the device empty the book's annotations locally
        rows = (calibre_db.session.query(db.Annotations)
                .filter(db.Annotations.book == book.id,
                        db.Annotations.user_type == "local",
                        db.Annotations.user == current_user.name)
                .all())
        annotations = [annot for annot in (_kobo_annotation_from_row(row) for row in rows)
                       if annot is not None]
        return jsonify({"annotations": annotations, "nextPageOffsetToken": None})

    # PATCH
    try:
        raw_body = request.get_data(cache=True)
        payload = json.loads(raw_body) if raw_body.strip() else {}
    except (ValueError, UnicodeDecodeError):
        log.warning("Received malformed annotations PATCH for book %s", entitlement_id)
        return make_response(jsonify({"error": "Malformed request"}), 400)
    if not isinstance(payload, dict):
        return make_response(jsonify({"error": "Malformed request"}), 400)
    updated = payload.get("updatedAnnotations") or []
    deleted = payload.get("deletedAnnotationIds") or []
    if not isinstance(updated, list) or not isinstance(deleted, list):
        return make_response(jsonify({"error": "Malformed request"}), 400)
    deleted = [annot_id for annot_id in deleted if isinstance(annot_id, str)]

    if not _ensure_annotations_tables():
        return make_response(jsonify({"error": "Annotation storage temporarily unavailable"}), 503)
    try:
        stored_ids = _store_annotations(book, updated, deleted, current_user.name)
    except Exception:
        calibre_db.session.rollback()
        log.exception("Failed to store Kobo annotations for book %s", entitlement_id)
        return make_response(jsonify({"error": "Annotation storage temporarily unavailable"}), 503)
    log.info("Stored %d Kobo annotation(s) and deleted %d for book %s (user %s)",
             len(stored_ids), len(deleted), book.id, current_user.name)
    # The bare 204 shape the device receives from Kobo on a successful PATCH
    response = make_response("", 204)
    response.headers["Content-Type"] = "text/html"
    return response


@csrf.exempt
@readingservices_api_v3.route("/content/checkforchanges", methods=["POST"])
@requires_reading_services_auth
def handle_check_for_changes():
    raw_body = request.get_data(cache=True)
    try:
        entries = json.loads(raw_body)
    except (TypeError, ValueError, UnicodeDecodeError):
        entries = None
    if not isinstance(entries, list) or any(
            not isinstance(entry, dict) or not isinstance(entry.get("ContentId"), str)
            for entry in entries):
        log.warning("Not proxying an unrecognized Kobo checkforchanges request")
        return jsonify([])

    outbound_entries = []
    for entry in entries:
        # OWNERSHIP_UNKNOWN is deliberately treated as owned: during a database
        # outage we suppress Kobo-cloud annotation sync rather than risk the
        # device replacing its local highlights with an empty set
        if resolve_entitlement_ownership(entry["ContentId"]) is None and config.config_kobo_proxy:
            outbound_entries.append(entry)
    if not outbound_entries:
        return jsonify([])

    try:
        upstream = _make_request_to_reading_services(
            data=json.dumps(outbound_entries, separators=(",", ":")).encode("utf-8"))
    except Exception as e:
        log.error("Failed to reach Kobo's reading services: {}".format(e))
        return jsonify([])
    if upstream.status_code in (401, 403):
        # Propagate auth errors so the device re-authenticates instead of
        # triggering a destructive annotation GET
        return make_response(upstream.content, upstream.status_code)
    try:
        upstream_entries = upstream.json()
    except ValueError:
        upstream_entries = None
    if not isinstance(upstream_entries, list) or any(
            not (isinstance(entry, str)
                 or (isinstance(entry, dict) and isinstance(entry.get("ContentId"), str)))
            for entry in upstream_entries):
        log.warning("Discarding an unrecognized Kobo checkforchanges response")
        return jsonify([])
    result = []
    for entry in upstream_entries:
        content_id = entry if isinstance(entry, str) else entry["ContentId"]
        if resolve_entitlement_ownership(content_id) is None:
            result.append(entry)
    return jsonify(result)


@csrf.exempt
@readingservices_userstorage.route("/Metadata", methods=["GET"])
def handle_user_storage_metadata():
    if config.config_kobo_sync and not config.config_kobo_proxy:
        # Lets the device continue syncing without consulting Kobo
        response = jsonify({})
        response.cache_control.no_store = True
        return response
    return _proxy_to_kobo_reading_services()


@csrf.exempt
@readingservices_userstorage.route("/<path:subpath>", methods=["GET", "POST", "PUT", "PATCH", "DELETE"])
@requires_reading_services_auth
def handle_user_storage(subpath):
    if config.config_kobo_proxy:
        return _proxy_to_kobo_reading_services()
    return make_response(jsonify({}))


@csrf.exempt
@readingservices_api_v3.route("/<path:subpath>", methods=["GET", "POST", "PUT", "PATCH", "DELETE"])
@requires_reading_services_auth
def handle_unknown_reading_service_request(subpath):
    if _is_check_for_changes_path(request.path):
        return handle_check_for_changes()
    log.debug("Unimplemented reading services request received: %s "
              "(request is forwarded to kobo if configured)", request.base_url)
    if config.config_kobo_proxy:
        return _proxy_to_kobo_reading_services()
    return make_response(jsonify({}))
