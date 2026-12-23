/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture

/-!
# Separated feet

The feet of two chords on one edge keep their order when the knot is pushed off by a small distance,
unless they come very near to each other: nearer than a small multiple of their distance to the ends
of the edge.

## Main definitions

* `Kontsevich.FramedLimit.endDist`: the distance of a height to the nearer end of an edge.
* `Kontsevich.FramedLimit.IsSeparated`: no foot on the knot and foot on the copy of different chords
  come too near to each other on one edge.
-/

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

/-- The distance of a height to the nearer end of an edge. -/
def endDist (M : Picture) (e : Fin M.c) (t : ℝ) : ℝ := min (t - M.lo e) (M.hi e - t)

/-- No foot on the knot and foot on the copy of different chords of the word come too near to each
other on one edge. -/
def IsSeparated (M : Picture) (r : ℝ) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (τ : Fin m → ℝ) :
    Prop :=
  ∀ i j, i ≠ j → (w i).1 = (w j).2 → r * endDist M (w j).2 (τ j) < |τ i - τ j|

end Kontsevich.FramedLimit

end
