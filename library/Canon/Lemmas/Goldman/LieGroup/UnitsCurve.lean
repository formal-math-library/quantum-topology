/-
Curves and conjugations in the Lie group of units of a normed algebra.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Differentials in the units of a normed algebra

The inclusion of the units in the algebra is the chart, so differentials are derivatives of the
composite with it.

## Main results

* `Units.mfderiv_curve_apply_one`: the velocity of a curve of units.
* `Units.mfderiv_conj_apply`: the differential at `1` of a conjugation is the conjugation.
-/

open scoped Manifold ContDiff Topology

namespace Units

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*}
  [NormedRing R] [CompleteSpace R] [NormedAlgebra 𝕜 R]

/-- The velocity of a curve of units is the derivative of the curve in the algebra. -/
theorem mfderiv_curve_apply_one {f : 𝕜 → Rˣ} {s : 𝕜} {w : R}
    (hf : HasDerivAt (fun t => (f t : R)) w s) :
    mfderiv 𝓘(𝕜, 𝕜) 𝓘(𝕜, R) f s (1 : 𝕜) = w := by
  have hc : ContinuousAt f s :=
    (Units.isOpenEmbedding_val.toIsInducing.continuousAt_iff).2 hf.continuousAt
  have hm : HasMFDerivAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, R) f s (ContinuousLinearMap.toSpanSingleton 𝕜 w) := by
    refine ⟨hc, ?_⟩
    simp only [writtenInExtChartAt, Function.comp_def, mfld_simps]
    exact hf.hasFDerivAt.hasFDerivWithinAt
  rw [hm.mfderiv]
  exact one_smul 𝕜 w

/-- The differential at `1` of the conjugation by a unit `g` is `X ↦ g X g⁻¹`. -/
theorem mfderiv_conj_apply (g : Rˣ) (X : R) :
    mfderiv 𝓘(𝕜, R) 𝓘(𝕜, R) (fun x : Rˣ => g * x * g⁻¹) 1 X = (g : R) * X * (↑g⁻¹ : R) := by
  have hc : ContinuousAt (fun x : Rˣ => g * x * g⁻¹) 1 :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
  have hm : HasMFDerivAt 𝓘(𝕜, R) 𝓘(𝕜, R) (fun x : Rˣ => g * x * g⁻¹) 1
      (ContinuousLinearMap.mulLeftRight 𝕜 R (g : R) (↑g⁻¹ : R)) := by
    refine ⟨hc, ?_⟩
    simp only [writtenInExtChartAt, mfld_simps]
    have h1 : Filter.EventuallyEq (𝓝 ((1 : Rˣ) : R))
        ((Units.val ∘ (fun x : Rˣ => g * x * g⁻¹)) ∘ (chartAt R (1 : Rˣ)).symm)
        (ContinuousLinearMap.mulLeftRight 𝕜 R (g : R) (↑g⁻¹ : R)) := by
      filter_upwards [(chartAt R (1 : Rˣ)).open_target.mem_nhds (by
        simp)] with z hz
      have := (chartAt R (1 : Rˣ)).right_inv hz
      simp only [Function.comp_apply, Units.val_mul, ContinuousLinearMap.mulLeftRight_apply]
      rw [Units.chartAt_apply] at this
      rw [this]
    refine (ContinuousLinearMap.hasFDerivAt _).hasFDerivWithinAt.congr_of_eventuallyEq
      (h1.filter_mono nhdsWithin_le_nhds) ?_
    exact h1.eq_of_nhds
  rw [hm.mfderiv]
  exact ContinuousLinearMap.mulLeftRight_apply 𝕜 R (g : R) (↑g⁻¹ : R) X

end Units
