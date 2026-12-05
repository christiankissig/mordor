#!/usr/bin/env bash
# The static playground (W5, #181): the web UI (web/frontend/) with the
# browser build's worker instead of the server, as plain files.
#
#   wasm/static.sh Z3DIR OUT
#
# Z3DIR is wasm/z3/build.sh's out/. Build first, from the repository's root:
#
#   dune build ./web/export_static.exe
#   dune build --profile browser --build-dir _build-js ./wasm/worker.bc.js
#
# OUT gets index.html, manual.html and static/ from web/frontend/, with
# static/js/config.js naming the worker; mordor/ (wasm/dist.sh's files); and
# data/ (examples.json and tests.json, what the server's GET endpoints would
# serve). Any static file server will do: python3 -m http.server -d OUT.
set -euo pipefail
Z3DIR=$1 OUT=$2
ROOT=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$OUT/data"
cp -r "$ROOT/web/frontend/index.html" "$ROOT/web/frontend/manual.html" "$ROOT/web/frontend/static" "$OUT/"
chmod -R u+w "$OUT"
"$ROOT/wasm/dist.sh" "$Z3DIR" "$OUT/mordor" > /dev/null
# The page's scripts and stylesheets, the worker and worker.bc.js are fetched
# by URLs that carry a hash of their contents: a browser holding an older copy
# under the bare URL (or keeping a worker's importScripts across reloads) gets
# this build's, never a mix of an old worker and a new page. worker_boot.js
# passes its own ?v= on to worker.bc.js.
V=$(cat "$OUT"/static/js/*.js "$OUT"/static/css/*.css "$OUT"/mordor/worker_boot.js \
  "$OUT"/mordor/worker.bc.js | sha1sum | cut -c1-12)
cat > "$OUT/static/js/config.js" <<JS
// The static build (wasm/static.sh): runs go to the browser build's worker.
window.MORDOR_CONFIG = { transport: 'worker', worker: 'mordor/worker_boot.js?v=$V', data: 'data/' };
JS
sed -i -E "s#(src|href)=\"(static/[^\"?]+)\"#\1=\"\2?v=$V\"#g" "$OUT/index.html" "$OUT/manual.html"
(cd "$ROOT" && ./_build/default/web/export_static.exe "$OUT/data")
du -sh "$OUT"
