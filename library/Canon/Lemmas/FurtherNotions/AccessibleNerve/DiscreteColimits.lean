import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.DiscreteValuesComponents
import Canon.Lemmas.InfinityCat.Filtered.FunctorCommaColimit
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding
import Canon.Lemmas.InfinityCat.Transport.UliftCocone
import Canon.Lemmas.FurtherNotions.AccessibleNerve.EmbeddingColimits
import Canon.Lemmas.FurtherNotions.AccessibleNerve.FilteredValues
import Canon.Lemmas.FurtherNotions.AccessibleNerve.HomotopyDiagram
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpacesColimit
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalFunctors
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalNerve

/-!
# Filtered colimits of sets in the infinity-category of spaces

Sets are a full subcategory of spaces, and the embedding preserves filtered colimits: a filtered
colimit of sets is their homotopy colimit.

## Main results

* `FurtherNotions.AccessibleNerve.isFullEmbedding_discreteMap`
* `FurtherNotions.AccessibleNerve.isCardinalContinuous_discreteMap`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open DerivedGeometry InfinityCat SatakeTheory SatakeTheory.AnimatedEquivalence SatakeTheory.IndCompletion
open CoherentNerve (vertexOf)

noncomputable section

namespace FurtherNotions.AccessibleNerve

/-- **Filtered colimits of sets are colimits of spaces.** -/
theorem exists_isColimitCocone_discrete {K : SSet.{0}}
    (hK : SSet.IsCardinalFiltered.{0} Cardinal.aleph0 K)
    (q : SSet.uliftFunctor.{1, 0}.obj K ⟶ nerve (Type 0)) :
    ∃ (T : Type 0) (h : SSet.uliftFunctor.{1, 0}.obj K ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{0}),
      ι₀ ≫ h = q ≫ discreteMap ∧ InfinityCat.IsColimitCocone h (discreteSpaceVertex T) := by
  have : Quasicategory K := hK.1
  have : Fact (Cardinal.aleph0.{0}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  obtain ⟨η, hη, hq⟩ := exists_toNerve_comp_liftedFunctor q
  let A := ((truncation 2).obj K).HomotopyCategory
  have := isCardinalFiltered_homotopyCategory hK
  have : IsFiltered A := isFiltered_of_isCardinalFiltered A Cardinal.aleph0.{0}
  let Q : A ⥤ Type 0 := liftedFunctor q
  let X : Over (nerve A) := Over.mk η
  have : Quasicategory X.left := hK.1
  have hw := isWeakEquivalence_valuesToApex X (exists_cylinder_of_isCardinalFiltered hK)
    (fun v _ f ↦ exists_edge_of_toNerve hη v f) (colimit.isColimit Q)
  have hc := isColimitCocone_labellingOfMap (G := Q ⋙ discreteKanComplex)
    (S := discreteKanComplex.obj (colimit Q)) hw
  refine ⟨colimit Q, _, ?_, hc⟩
  rw [CoherentNerve.StrictCocone.ι₀_cylinder]
  exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (discreteMap.app d) (hq x.down)

/-- A functor whose values are discrete spaces comes from its components. -/
theorem areNaturallyEquivalent_components {K : SSet.{u + 1}} (G : K ⟶ infinityCategoryOfSpaces.{u})
    (hG : ∀ k, G.app _ k ∈ imageClosure discreteMap.{u}) :
    AreNaturallyEquivalent G ((G ≫ componentsMap) ≫ discreteMap) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  refine ⟨G ▷ (Δ[1] : SSet.{u + 1}) ≫ componentsTransformation.{u}, ?_, ?_, fun k ↦ ?_⟩
  · rw [ι₀_comp_assoc, ι₀_componentsTransformation, Category.comp_id]
  · rw [ι₁_comp_assoc, ι₁_componentsTransformation, Category.assoc]
  · obtain ⟨T, ⟨m⟩⟩ := hG k
    obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective T
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso m.symm
    refine isInvertibleEdge_of_edge_eq (f := componentsEdge (G.app _ k)) ?_
      (isInvertibleEdge_componentsEdge he)
    refine (component_eq_app_σ componentsTransformation (G.app _ k)).symm.trans
      (congrArg SSet.yonedaEquiv ?_)
    rw [lift_whiskerRight_assoc, const_comp]

/-- **Sets are a full subcategory of spaces.** -/
theorem isFullEmbedding_discreteMap : IsFullEmbedding discreteMap.{u} := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  refine ⟨inferInstance, inferInstance, (InfinityCat.fullSubcomplex _ _).ι ≫ componentsMap, ?_, ?_⟩
  · rw [← Category.assoc, toImageClosure_ι, discreteMap_comp_componentsMap]
    exact CoherentNerve.areNaturallyEquivalent_nerveMap componentsConstantIso.symm
  · refine areNaturallyEquivalent_of_comp_ι ?_
    rw [Category.assoc, toImageClosure_ι, Category.id_comp]
    exact (areNaturallyEquivalent_components (InfinityCat.fullSubcomplex _ _).ι fun k ↦
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 k.2).symm

/-- **The embedding of sets in spaces preserves filtered colimits.** -/
theorem isCardinalContinuous_discreteMap {κ : Cardinal.{0}} (hκ : Cardinal.aleph0 ≤ κ) :
    IsCardinalContinuous κ discreteMap.{0} := by
  have := quasicategory_infinityCategoryOfSpaces.{0}
  refine isCardinalContinuous_iff.2 fun K hK hf h x hx ↦ ?_
  obtain ⟨K₀, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{1, 0} K
  have hK₀ : SSet.IsCardinalFiltered.{0} Cardinal.aleph0 K₀ :=
    (isCardinalFiltered_ulift_iff e _).1
      ⟨hf.1, fun A q hA ↦ hf.2 A q (hA.trans_le (Cardinal.lift_le.2 hκ))⟩
  obtain ⟨T, c, hc₀, hc⟩ := exists_isColimitCocone_discrete hK₀ (e.hom ≫ ι₀ ≫ h)
  refine isColimitCocone_comp_of_isFullEmbedding isFullEmbedding_discreteMap hx
    (hc.iso_comp e.symm) ?_ (app_mem_imageClosure _ _)
  rw [ι₀_comp_assoc, hc₀]
  simp

end FurtherNotions.AccessibleNerve

end
