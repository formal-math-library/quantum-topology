/-
The sphere at infinity of the Klein model.
-/
import Canon.Hyperbolic.CanonicalDecomposition

/-!
# The sphere at infinity of the Klein model

## Main results

* `Hyperbolic.sum_sq_kleinPoint`: the points at infinity have norm one in the Klein model.
-/

noncomputable section

open Complex
open scoped OnePoint

namespace Hyperbolic

/-- The points at infinity lie on the unit sphere of the Klein model. -/
theorem sum_sq_kleinPoint (p : OnePoint ℂ) :
    kleinPoint p 0 ^ 2 + kleinPoint p 1 ^ 2 + kleinPoint p 2 ^ 2 = 1 := by
  induction p using OnePoint.rec with
  | infty => simp [kleinPoint, idealPointMatrix]
  | coe x =>
    have h : normSq x + 1 ≠ 0 := by nlinarith [normSq_nonneg x]
    simp [kleinPoint, idealPointMatrix]
    field_simp
    rw [normSq_apply]
    ring

end Hyperbolic

end
