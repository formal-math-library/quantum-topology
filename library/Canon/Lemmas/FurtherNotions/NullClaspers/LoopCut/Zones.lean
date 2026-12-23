/-
The maps and regions in the construction of a cut of a loop.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Clasper.HopfClasp

/-!
# Room for a clasp in a node

To cut a loop at a node, a clasp is placed between the band at slot `0` and the rest of the node.
This file makes room for it.

## Main definitions

* `FurtherNotions.NullClaspers.LoopCut.stretch`: the model space with a thin slab in front of the band
  at slot `0` stretched.
* `FurtherNotions.NullClaspers.LoopCut.farZone`: the region of the clasp around the far end of its
  second ring.
-/

open Set Clasper
open SmoothReparam (step)

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- The slab `777/500 ≤ Re ζ ≤ 311/200` is stretched by the length `5`. -/
def stretch : ℝ × ℂ → ℝ × ℂ := updRe fun p => p.2.re + 5 * step (777 / 500) (311 / 200) p.2.re

/-- The points around the far end of the second ring of the clasp, off a thin solid torus along it,
and all points beyond the clasp. -/
def farZone : Set (ℝ × ℂ) :=
  {z | 63 / 10 < z.2.re ∨ 6 < z.2.re ∧ 4 * |z.2.im| < z.2.re - 21 / 5 ∧
    ∀ t (w : ℂ), ‖w‖ ≤ 1 / 500 → stdFlip false (stdTube (t, w)) ≠ z}

end FurtherNotions.NullClaspers.LoopCut

end
