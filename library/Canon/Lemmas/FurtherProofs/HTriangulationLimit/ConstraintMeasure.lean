import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic

/-!
# The constraint measure in linear coordinates

Up to a positive constant the constraint measure of a triangulation with independent forms is any
Haar measure of linear coordinates on the common zero set of the forms.

## Main results

* `FurtherProofs.HTriangulationLimit.exists_constraintMeasure_eq_smul_map`
-/

open MeasureTheory Measure QuantumTeichmuller
open scoped NNReal

namespace FurtherProofs.HTriangulationLimit

/-- **The constraint measure in linear coordinates** on the common zero set of the forms. -/
theorem exists_constraintMeasure_eq_smul_map {X : OrderedTriangulation}
    (hX : Function.Surjective X.faceForms) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure]
    {L : P →ₗ[ℝ] X.Face → ℝ} (hL : Function.Injective L)
    (hr : LinearMap.range L = LinearMap.ker X.faceForms) :
    ∃ C : ℝ≥0, 0 < C ∧ X.constraintMeasure = C • ν.map L := by
  obtain ⟨ν', hν', hmap⟩ := OrderedTriangulation.exists_map_subtype_eq_constraintMeasure hX
  let e : P ≃ₗ[ℝ] LinearMap.ker X.faceForms :=
    (LinearEquiv.ofInjective L hL).trans (LinearEquiv.ofEq _ _ hr)
  have he : (ν.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map _
  refine ⟨addHaarScalarFactor ν' (ν.map e), addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  have hem : Measurable e := e.toLinearMap.continuous_of_finiteDimensional.measurable
  refine hmap.symm.trans ((congrArg _ (isAddLeftInvariant_eq_smul ν' (ν.map e))).trans ?_)
  rw [Measure.map_smul, Measure.map_map measurable_subtype_coe hem]
  rfl

end FurtherProofs.HTriangulationLimit
