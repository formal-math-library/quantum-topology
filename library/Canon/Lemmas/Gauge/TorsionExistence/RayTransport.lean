/-
Unitary primitives of flat skew-adjoint one-forms on balls.
-/
import Canon.Lemmas.Analysis.FlatPrimitive
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Unitary primitives

Let `a` be a smooth one-form on a ball of a finite-dimensional space with skew-adjoint values in a
finite-dimensional C⋆-algebra, and let it be flat: `da + a ∧ a = 0`.  The primitive `g` of
`FlatPrimitive.exists_primitive`, with `dg = g a` and one at the centre, is unitary, since the
derivative of `g g⋆` vanishes.

## Main results

* `Gauge.exists_unitary_primitive`: the function `g`.
-/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸]

/-- **A flat skew-adjoint one-form has a unitary primitive on every smaller ball.** -/
theorem exists_unitary_primitive {a : E → E →L[ℝ] 𝔸} {c : E} {r R : ℝ} (hrR : r < R)
    (ha : ContDiffOn ℝ ∞ a (ball c R)) (hskew : ∀ x ∈ ball c R, ∀ v, star (a x v) = -a x v)
    (hflat : ∀ x ∈ ball c R, ∀ u v,
      fderiv ℝ a x u v - fderiv ℝ a x v u + (a x u * a x v - a x v * a x u) = 0) :
    ∃ g : E → 𝔸, ContDiff ℝ ∞ g ∧ ∀ y ∈ ball c r,
      g y * star (g y) = 1 ∧ star (g y) * g y = 1 ∧
        HasFDerivAt g ((ContinuousLinearMap.mul ℝ 𝔸 (g y)).comp (a y)) y := by
  obtain ⟨g, hg, hg1, hgd⟩ := FlatPrimitive.exists_primitive hrR ha hflat
  refine ⟨g, hg, fun y hy => ?_⟩
  have hd : ∀ z ∈ ball c r, HasFDerivWithinAt (fun z => g z * star (g z)) (0 : E →L[ℝ] 𝔸)
      (ball c r) z := fun z hz => by
    refine (((hgd z hz).mul' (hgd z hz).star).congr_fderiv ?_).hasFDerivWithinAt
    refine ContinuousLinearMap.ext fun v => ?_
    have hR : z ∈ ball c R := ball_subset_ball hrR.le hz
    simp [hskew z hR v, mul_assoc]
  have hc : c ∈ ball c r := mem_ball_self ((dist_nonneg.trans_lt (mem_ball.1 hy)))
  have hu : g y * star (g y) = 1 := by
    have := (convex_ball c r).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hd
      (fun z _ => by simp) hc hy
    simpa [hg1, sub_eq_zero] using this
  refine ⟨hu, ?_, hgd y hy⟩
  have hsurj : Function.Surjective (LinearMap.mulLeft ℝ (g y)) := fun z =>
    ⟨star (g y) * z, by simp [← mul_assoc, hu]⟩
  refine (LinearMap.injective_iff_surjective.2 hsurj) ?_
  simp [← mul_assoc, hu]

end Gauge
