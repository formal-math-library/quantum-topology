import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepTrivialFibration
import Canon.Lemmas.InfinityTwo.StrictModelIsTwoCategory
import Canon.Lemmas.InfinityTwo.TrivialFibrationCores

/-!
# Strict models are fibrant in both directions

For a strict model of an (∞,2)-category, the cores of the maps from every simplicial set to the
levels form a complete Segal space. So restriction along trivial cofibrations is a trivial fibration
on all these cores, and hence a trivial fibration.

## Main results

* `AdditionalLemmas.InfinityTwo.IsStrictModel.power`
* `AdditionalLemmas.InfinityTwo.IsStrictModel.isBifibrant`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory HigherFusion FoundationalLemmas.Joyal
open HigherCat Checks.FunctorSpace

namespace AdditionalLemmas.InfinityTwo

variable {H : SimplicialObject SSet.{u}}

/-- The powers of a strict model are strict models. -/
theorem IsStrictModel.power (hH : IsStrictModel H) (A : SSet.{u}) :
    IsStrictModel (H ⋙ ihom A) := by
  have h : ∀ {K L : SSet.{u}} (i : K ⟶ L),
      (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res i H) →
        (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res i (H ⋙ ihom A)) :=
    fun i hi => (MorphismProperty.arrow_mk_iso_iff _ (resPowerIso i H A)).2
      (SSet.trivialFibrations_ihom_map hi A)
  have := hH.kanComplex_zero
  exact ⟨hH.toIsReedyFibrant.power A, inferInstanceAs (SSet.KanComplex ((ihom A).obj (H _⦋0⦌))),
    fun p => h _ (hH.segal p), h _ hH.complete⟩

/-- **A strict model is fibrant in both directions.** -/
theorem IsStrictModel.isBifibrant (hH : IsStrictModel H) : IsBifibrant H := by
  refine ⟨hH.toIsReedyFibrant, fun {K L} i _ hi => ?_⟩
  have := hH.quasicategory_shapeSpace
  refine InfinityCat.rlp_monomorphisms_of_isIsofibration (hH.isIsofibration i)
    (isEquivalence_of_rlp_coreMap fun A => ?_)
  refine (MorphismProperty.arrow_mk_iso_iff _ (resCoreRowIso hH.toIsReedyFibrant i A)).1
    fun B C j hj => ?_
  have : Mono j := hj
  rw [hasLiftingProperty_res_iff]
  exact hi.hasLiftingProperty (isIsofibration_whiskerLeft (hH.power A).hasFibrantRestrictions
    (hH.power A).isCompleteSegalSpace j)

end AdditionalLemmas.InfinityTwo
