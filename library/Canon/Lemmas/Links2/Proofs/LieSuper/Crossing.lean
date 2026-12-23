import Canon.Lemmas.LieSuper.GlueSign
import Canon.Published2.InvariantTheory.Crossing

/-!
# Crossings of the edges of a matching

The sign of a matching in a state sum counts the crossings of its odd edges. The points have their
places in a row there; they are the official crossings in the order of the row.

## Main results

* `Published2.Links.LieSuper.crossing_iff`: for places in any row.
* `Published2.Links.LieSuper.crossing_iff_of_strictMono`: for ordered points in their order.
-/

open Function Published2.InvariantTheory

namespace Published2.Links.LieSuper

variable {H : Type*} {r : H → ℕ} (σ : PerfectMatching H) (a b : H)

/-- Two edges of a perfect matching of points at different places in a row cross exactly when they
do so officially, in the order of the places. -/
theorem crossing_iff (hr : Injective r) : Jacobi.Diagram.Crossing r σ.partner a b ↔
    letI := LinearOrder.lift' r hr
    σ.IsCrossing a b :=
  Iff.rfl

/-- For ordered points that stand in the row in their order the crossings are the official ones. -/
theorem crossing_iff_of_strictMono [LinearOrder H] (hr : StrictMono r) :
    Jacobi.Diagram.Crossing r σ.partner a b ↔ σ.IsCrossing a b :=
  and_congr hr.lt_iff_lt (and_congr hr.lt_iff_lt hr.lt_iff_lt)

end Published2.Links.LieSuper
