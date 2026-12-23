/-
The integral of a complex form by its real and imaginary parts.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.Integral.SupportParametrization

/-!
# Integrals of complex forms

The integral of a complex form of top degree over a compact oriented manifold has as real and
imaginary parts the integrals of those of the form. So cubic integrals of connections are integrals
over relative fundamental chains.

## Main results

* `Manifold.integral_eq_re_im`: the integral of a complex form by its real and imaginary parts.
-/

open Module MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {k : ℕ}

/-- The integral of a real form times a fixed vector is its integral times the vector. -/
theorem integral_smulRight [SigmaCompactSpace M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (o : Orientation I M)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (v : F) :
    integral I o (fun x => ((ContinuousLinearMap.id ℝ ℝ).smulRight v).compContinuousAlternatingMap
      (β x)) = integral I o β • v := by
  by_cases h : k = finrank ℝ E
  · unfold integral
    rw [dif_pos h, dif_pos h, finsum_smul]
    refine finsum_congr fun c => ?_
    rw [← integral_smul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact (smul_assoc _ _ _).symm
  · simp [integral, h]

/-- The integral of a complex form of top degree over a compact manifold by its real and
imaginary parts. -/
theorem integral_eq_re_im [CompactSpace M] (o : Orientation I M)
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ} (hα : IsSmoothForm I α)
    (hk : k = finrank ℝ E) :
    integral I o α =
      ⟨integral I o fun x => Complex.reCLM.compContinuousAlternatingMap (α x),
        integral I o fun x => Complex.imCLM.compContinuousAlternatingMap (α x)⟩ := by
  have hL : ∀ L : ℂ →L[ℝ] ℝ, ∀ v : ℂ, IsSmoothForm I fun x =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v).compContinuousAlternatingMap
        (L.compContinuousAlternatingMap (α x)) := fun L v =>
    IsSmoothForm.clm_comp contMDiff_const
      (IsSmoothForm.clm_comp (L := fun _ => L) contMDiff_const hα)
  have hsum : α = fun x => ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)).compContinuousAlternatingMap
      (Complex.reCLM.compContinuousAlternatingMap (α x)) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compContinuousAlternatingMap
        (Complex.imCLM.compContinuousAlternatingMap (α x)) := by
    funext x
    ext w
    exact (by simp : ∀ z : ℂ, z = z.re • (1 : ℂ) + z.im • Complex.I) _
  conv_lhs => rw [hsum]
  rw [integral_add_of_continuousInCharts I o (hL _ _).continuousInCharts
    (hL _ _).continuousInCharts hk, integral_smulRight, integral_smulRight]
  apply Complex.ext <;> simp

end Manifold
