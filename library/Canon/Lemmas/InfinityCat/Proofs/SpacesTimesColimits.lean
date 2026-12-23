import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Fold
import Canon.Lemmas.InfinityCat.SpacesTimes

/-!
# The product of spaces is compatible with colimits

The product with a fixed space has a right adjoint, so it preserves colimits.

## Main results

* `InfinityCat.SpacesTimes.isCompatibleWithColimitsOfShape_proj`
-/

universe u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory

noncomputable section

namespace InfinityCat.SpacesTimes

open CoherentNerve FurtherNotions

/-- **Spaces with their products are compatible with small colimits.** -/
theorem isCompatibleWithColimitsOfShape_proj {K : SSet.{u + 1}} (hK : ∀ m, Small.{u} (K.obj m)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) proj.{u} := by
  refine ComparisonTheorems.TCPresentation.isCompatibleWithColimitsOfShape_of_fold
    isSymmetricMonoidal_proj ((hasColimitsOfShape_kanComplexNerve hK).of_iso underlyingIso)
      fun y => ?_
  obtain ⟨v, rfl⟩ : ∃ v, underlyingIso.hom.app _ v = y :=
    ((isIso_iff_bijective (underlyingIso.{u}.hom.app _)).1 inferInstance).2 y
  obtain ⟨A, rfl⟩ := exists_eq_vertexOf v
  -- the pairs with second member `A`
  let H := ObjectTuple.lift ![EnrichedFunctor.id SSet.{u} Kan.{u}, SpacesProduct.constant A]
  have key {T : EnrichedFunctor SSet.{u} (ObjectTuple 2 Kan.{u}) (ObjectTuple 1 Kan.{u})}
      {E : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u}} (h : mapOfEnriched H ≫ mapOfEnriched T =
        mapOfEnriched E ≫ mapOfEnriched ObjectTuple.ofObject) :
      (underlyingIso.inv ≫ mapOfEnriched H ≫ ofTuples 2) ≫
        inv (ofTuples 2) ≫ mapOfEnriched T ≫ ofTuples 1 =
          underlyingIso.inv ≫ mapOfEnriched E ≫ underlyingIso.hom := by
    rw [Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, reassoc_of% h]
    rfl
  refine ⟨underlyingIso.inv ≫ mapOfEnriched H ≫ ofTuples 2, _, fun i => _,
    isAssociatedFunctor_product, fun i => SpaceFamily.tupled.isAssociatedFunctor _
      (SpaceFamily.tupled.eval i) (SpaceFamily.tupled.isNatural_eval i)
        (SpaceFamily.tupled.map_eval i) (SpaceFamily.tupled.isStrictlyCoCartesian_eval i) rfl,
    ?_, ?_, ?_⟩
  · refine (congrArg (AreNaturallyEquivalent · (𝟙 _)) ((key (T := ObjectTuple.eval 0)
      (E := EnrichedFunctor.id SSet.{u} Kan.{u}) ?_).trans ?_)).mpr (areNaturallyEquivalent_refl _)
    · ext d S
      exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
    · rw [CoherentNerve.mapOfEnriched_id, Category.id_comp, Iso.inv_hom_id]
  · refine (congrArg (AreNaturallyEquivalent · (SSet.const _)) ((key (T := ObjectTuple.eval 1)
      (E := SpacesProduct.constant A) ?_).trans ?_)).mpr (areNaturallyEquivalent_refl _)
    · ext d S
      exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
    · rw [SpacesProduct.mapOfEnriched_constant, SSet.const_comp, SSet.comp_const]
  · refine (congrArg (PreservesColimitsOfShape K)
      (key (T := SpaceFamily.product.comp SSet.{u} ObjectTuple.ofObject)
        (E := SpacesProduct.tensorRight A) ?_)).mpr ?_
    · ext d S
      exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
    · exact PreservesColimitsOfShape.iso_comp_iso underlyingIso.symm underlyingIso
        fun h x hh => SpacesProduct.isColimitCocone_tensorRight A hh

end InfinityCat.SpacesTimes

end
