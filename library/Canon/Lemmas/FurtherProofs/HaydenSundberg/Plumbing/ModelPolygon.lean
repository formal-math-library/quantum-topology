/-
An integer polygon of the shape of the knot of the plumbing model.
-/
import Canon.Lemmas.Knot.PolygonChain.Check

/-!
# The polygon of the plumbing model

The knot of the plumbing model at its place in space, with the full turn of the four strands made
in quarter turns along straight edges.  The unit of length is `1 / 8`.

## Main definitions

* `FurtherProofs.HaydenSundberg.Plumbing.modelVertices`
-/

namespace FurtherProofs.HaydenSundberg.Plumbing

open Knot.PolygonChain

/-- The vertices of the polygon of the model, in order, in the unit `1 / 8`. -/
def modelVertices : List Point := [
  (192, 120, 8), (192, 136, 8), (192, 216, 8), (192, 232, 8), (192, 272, 8), (192, 272, -6),
  (48, 224, -7), (96, 80, -8), (240, 128, -9), (192, 272, -10), (192, 272, -16), (192, 224, -16),
  (336, 224, -16), (336, 224, 0), (200, 224, 0), (184, 224, 0), (104, 224, 0), (88, 224, 0),
  (-48, 224, 0), (-48, 224, -16), (96, 224, -16), (96, 272, -16), (96, 272, -10), (240, 224, -9),
  (192, 80, -8), (48, 128, -7), (96, 272, -6), (96, 272, 8), (96, 232, 8), (96, 216, 8),
  (96, 136, 8), (96, 120, 8), (96, 80, 8), (96, 80, -6), (240, 128, -7), (192, 272, -8),
  (48, 224, -9), (96, 80, -10), (96, 80, -16), (96, 128, -16), (-48, 128, -16), (-48, 128, 0),
  (88, 128, 0), (104, 128, 0), (184, 128, 0), (200, 128, 0), (336, 128, 0), (336, 128, -16),
  (192, 128, -16), (192, 80, -16), (192, 80, -10), (48, 128, -9), (96, 272, -8), (240, 224, -7),
  (192, 80, -6), (192, 80, 8)]

end FurtherProofs.HaydenSundberg.Plumbing
