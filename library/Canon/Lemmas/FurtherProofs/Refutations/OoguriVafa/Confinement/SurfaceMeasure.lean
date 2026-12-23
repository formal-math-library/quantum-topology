/-
The measure of a non-negative two-form on a Riemann surface.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SurfaceForms
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The measure of a non-negative two-form on a Riemann surface

The integrals of the multiples of a two-form that is non-negative for the complex orientation are
the integrals for a measure.

## Main results

* `FurtherProofs.OoguriVafa.exists_measure_integral_eq`
-/

open Manifold Module MeasureTheory Set SkeinCount
open scoped ContDiff CompactlySupported Manifold

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **The measure of a non-negative two-form**: the integrals of the multiples of the form by
continuous functions are the integrals of these functions for a finite measure. -/
theorem exists_measure_integral_eq {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ContinuousInCharts (𝓡∂ 2) α) (h0 : ∀ p, 0 ≤ density α p) :
    ∃ μ : Measure S, IsFiniteMeasure μ ∧ ∀ φ : S → ℝ, Continuous φ → ∫ p, φ p ∂μ =
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) fun p => φ p • α p := by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  have hc : ∀ φ : C_c(S, ℝ), ContinuousInCharts (𝓡∂ 2) fun p => φ p • α p := fun φ c v =>
    φ.continuous.continuousOn.smul (hα c v)
  let Λ : C_c(S, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun φ => integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) fun p => φ p • α p
      map_add' := fun φ ψ => by
        rw [← integral_add_of_continuousInCharts _ _ (hc φ) (hc ψ) hk]
        exact congrArg _ (funext fun p => add_smul _ _ _)
      map_smul' := fun r φ => by
        have h : (fun p => (r • φ) p • α p) = fun p => r • φ p • α p :=
          funext fun p => mul_smul _ _ _
        rw [h]
        exact integral_const_smul r }
    fun φ hφ => integral_nonneg_of_nonneg (BorderedRiemannSurface.orientation S)
      (α := fun p => φ p • α p) (by simp) hk fun p b hb =>
        mul_nonneg (hφ p) (apply_nonneg_of_orientation_eq (h0 p) b hb)
  refine ⟨RealRMK.rieszMeasure Λ, ⟨IsCompact.measure_lt_top isCompact_univ⟩, fun φ hφ => ?_⟩
  let f : C_c(S, ℝ) := ⟨⟨φ, hφ⟩, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ f

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
