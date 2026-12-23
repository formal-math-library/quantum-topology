/-
The additive group of the line in the chart `x ↦ x ^ 3`.
-/
import Canon.Lemmas.Manifold.CubicLine
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The line as a group with the chart `x ↦ x ^ 3`

In this chart the additive group of the line is a smooth manifold and a topological group, but not a
Lie group: doubling is the product with `8`, so the addition is not differentiable at `0`.

## Main results

* `FurtherTheory.exists_mfderiv_mul_ne`: the derivative of the addition at `0` is not the sum.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- In some chart of the line the derivative of the addition at `0` is not the sum. -/
theorem exists_mfderiv_mul_ne : ∃ _ : ChartedSpace ℝ (Multiplicative ℝ),
    IsManifold 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) ∧ ∀ D : ℝ × ℝ →L[ℝ] ℝ,
      D = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : Multiplicative ℝ × Multiplicative ℝ =>
        p.1 * p.2) (1, 1) → D (1, 1) ≠ 1 + 1 := by
  let φ : Multiplicative ℝ ≃ₜ ℝ := cubing
  let _ : ChartedSpace ℝ (Multiplicative ℝ) :=
    φ.toOpenPartialHomeomorph.singletonChartedSpace rfl
  refine ⟨inferInstance, φ.toOpenPartialHomeomorph.isManifold_singleton rfl, fun D hD h2 => ?_⟩
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun p : Multiplicative ℝ × Multiplicative ℝ => p.1 * p.2) (1, 1) := by
    by_contra hd
    have h0 : D = 0 := hD.trans (mfderiv_zero_of_not_mdifferentiableAt hd)
    norm_num [h0] at h2
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => φ (φ.symm p.1 * φ.symm p.2)) D (φ 1, φ 1) :=
    hD ▸ HasFDerivWithinAt.hasFDerivAt hd.hasMFDerivAt.2 (Filter.univ_mem' fun p => ⟨p, rfl⟩)
  -- the curve `t ↦ (t, t)`
  have h0 : φ 1 = 0 := show (0 : ℝ) ^ 3 = 0 by norm_num
  have h4 : HasDerivAt (fun t : ℝ => (t, t)) ((1 : ℝ), (1 : ℝ)) 0 :=
    HasDerivAt.prodMk (hasDerivAt_id' 0) (hasDerivAt_id' 0)
  have h5 : HasDerivAt (fun t : ℝ => 8 * t) (1 + 1) 0 := by
    rw [h0] at h3
    refine h2 ▸ (h3.comp_hasDerivAt_of_eq (0 : ℝ) h4 rfl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    show 8 * t = (cubing.symm t + cubing.symm t) ^ 3
    rw [← two_mul, mul_pow, cubing_symm_pow]
    norm_num
  have h6 := h5.unique ((hasDerivAt_id' (0 : ℝ)).const_mul 8)
  norm_num at h6

end FurtherTheory
