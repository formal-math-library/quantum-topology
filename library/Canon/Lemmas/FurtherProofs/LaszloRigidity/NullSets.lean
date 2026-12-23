/-
Null sets of parameters for the phases of linear functionals.
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Null sets for three phases

Three independent linear functionals on a real vector space agree with three functions of one
complex variable on a null set, because the image of a plane in a space of dimension three is one.
The same holds for their phases.

## Main result

* `LaszloRigidity.measure_setOf_exists_exp_eq`
-/

open Complex MeasureTheory Set

noncomputable section

namespace LaszloRigidity

/-- The image of a plane in a space of dimension three is a null set. -/
theorem volume_image_eq_zero {U : Set ℂ} {Φ : ℂ → Fin 3 → ℝ} (hΦ : DifferentiableOn ℝ Φ U) :
    volume (Φ '' U) = 0 := by
  let q : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj 0).smulRight 1 + (ContinuousLinearMap.proj 1).smulRight I
  let P : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj 2)
  have hS : Φ '' U ⊆ (Φ ∘ q) '' {v | v ∈ P ∧ q v ∈ U} := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : q ![y.re, y.im, 0] = y := by simp [q]
    exact ⟨![y.re, y.im, 0], ⟨rfl, by rwa [h1]⟩, congrArg Φ h1⟩
  refine measure_mono_null hS
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hΦ.comp q.differentiable.differentiableOn fun v hv => hv.2)
      (measure_mono_null (t := P) (fun v hv => hv.1)
        (Measure.addHaar_submodule _ _ fun h => ?_)))
  have h1 : (Pi.single 2 1 : Fin 3 → ℝ) ∈ P := h ▸ Submodule.mem_top
  simp [P] at h1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The inverse image of a null set under a linear map onto another space. -/
theorem measure_preimage_eq_zero {L : V →ₗ[ℝ] (Fin 3 → ℝ)} (hL : Function.Surjective L)
    {A : Set (Fin 3 → ℝ)} (hA : volume A = 0) : μ (L ⁻¹' A) = 0 := by
  refine measure_mono_null (preimage_mono (subset_toMeasurable volume A)) ?_
  have h1 := (ae_comp_linearMap_mem_iff L μ volume hL
    (measurableSet_toMeasurable volume A).compl).2 (by
      rw [ae_iff]
      simpa using hA)
  rw [ae_iff] at h1
  simpa using! h1

/-- **Phases of independent functionals**: the phases of three functionals agree with those of
functions of one complex variable on a null set. -/
theorem measure_setOf_exists_exp_eq {L : V →ₗ[ℝ] (Fin 3 → ℝ)} (hL : Function.Surjective L)
    {U : Set ℂ} {Φ : ℂ → Fin 3 → ℝ} (hΦ : DifferentiableOn ℝ Φ U) :
    μ {a | ∃ y ∈ U, ∀ l, Circle.exp (L a l) = Circle.exp (Φ y l)} = 0 := by
  refine measure_mono_null
    (t := ⋃ n : Fin 3 → ℤ, L ⁻¹' ((fun y l => Φ y l + n l * (2 * Real.pi)) '' U)) ?_
    (measure_iUnion_null fun n => measure_preimage_eq_zero μ hL (volume_image_eq_zero
      (hΦ.add (differentiableOn_const fun l => (n l : ℝ) * (2 * Real.pi)))))
  rintro a ⟨y, hy, h⟩
  choose n hn using fun l => Circle.exp_eq_exp.1 (h l)
  exact mem_iUnion.2 ⟨n, y, hy, funext fun l => (hn l).symm⟩

end LaszloRigidity

end
