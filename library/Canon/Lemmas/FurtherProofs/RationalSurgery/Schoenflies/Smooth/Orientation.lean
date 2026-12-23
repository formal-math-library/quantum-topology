/-
The sign of the Jacobian of a homeomorphism which is smooth off one point.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Orientation of a homeomorphism smooth off one point

Let `H` be a homeomorphism of a real normed space `E` of finite dimension at least two which is
smooth off the origin and whose inverse is smooth off `H 0`.  Its Jacobian determinant vanishes
nowhere off the origin and the punctured space is connected, so the determinant has one sign
there.  The inversion in a unit sphere has negative determinant at every point and a reflection
in a hyperplane has determinant `-1`; so a homeomorphism which agrees near the unit sphere with
`W ∘ inversion`, where `W` has positive determinant, becomes one of positive determinant with
the same image of the unit sphere when it is composed with a reflection.
-/

open Set Metric Topology Filter
open scoped ContDiff

namespace FurtherProofs.RationalSurgery.Schoenflies

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain rule for a homeomorphism that is smooth at `z` with inverse smooth at the image of
`z`: the Jacobian determinants of the inverse and of the map multiply to one. -/
theorem det_fderiv_symm_mul_det_fderiv (H : E ≃ₜ E) {z : E} (hs : ContDiffAt ℝ ∞ H z)
    (hs' : ContDiffAt ℝ ∞ H.symm (H z)) :
    (fderiv ℝ H.symm (H z)).det * (fderiv ℝ H z).det = 1 := by
  have h1 : HasFDerivAt H (fderiv ℝ H z) z := (hs.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt H.symm (fderiv ℝ H.symm (H z)) (H z) :=
    (hs'.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (H.symm ∘ H) ((fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z)) z :=
    h2.comp z h1
  have h4 : (H.symm ∘ H : E → E) = id := funext fun x => H.symm_apply_apply x
  rw [h4] at h3
  have h5 : (fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z) = ContinuousLinearMap.id ℝ E :=
    h3.unique (hasFDerivAt_id z)
  show LinearMap.det ((fderiv ℝ H.symm (H z) : E →L[ℝ] E) : E →ₗ[ℝ] E) *
    LinearMap.det ((fderiv ℝ H z : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
  rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, h5,
    ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- The Jacobian determinant of a homeomorphism that is smooth at `z` with inverse smooth at
the image of `z` does not vanish at `z`. -/
theorem det_fderiv_ne_zero (H : E ≃ₜ E) {z : E} (hs : ContDiffAt ℝ ∞ H z)
    (hs' : ContDiffAt ℝ ∞ H.symm (H z)) : (fderiv ℝ H z).det ≠ 0 :=
  right_ne_zero_of_mul_eq_one (det_fderiv_symm_mul_det_fderiv H hs hs')

end Normed

end FurtherProofs.RationalSurgery.Schoenflies
