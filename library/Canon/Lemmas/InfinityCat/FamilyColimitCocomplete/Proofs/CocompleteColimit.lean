import Canon.Lemmas.InfinityCat.FamilyColimitCocomplete.Proofs.Universal
import Canon.Lemmas.InfinityCat.FamilyColimitPrL.Proofs.Comparison
import Canon.Lemmas.InfinityCat.ModuleTensorRealization.Proofs.Realization

/-!
# Small colimits of presentable infinity-categories among those with small colimits

A colimit cocone under a small diagram of presentable infinity-categories and functors that preserve
small colimits is also a colimit cocone in the larger infinity-category of infinity-categories with
small colimits: the functor out of the elements of the diagram is universal for all of these.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3 and Proposition 5.5.3.13.

## Main results

* `InfinityCat.isEquivalenceBetween_of_isColimitCocone_mapCocone`
* `InfinityCat.exists_isColimitCocone_cocompleteCategories`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)
open InfinityCat.BarRealization

namespace InfinityCat

/-- A presentable infinity-category has small colimits. -/
theorem IsPresentableCategory.isCocompleteCategory {E : SSet.{u}}
    (hE : IsPresentableCategory.{w} E) : IsCocompleteCategory.{w} E :=
  let ⟨h, hE⟩ := hE
  ⟨h, hE.1⟩

/-- Diagrams of presentable infinity-categories are diagrams of infinity-categories with small
colimits. -/
theorem presentableSubcategory_le : presentableSubcategory.{w, u} ≤ cocompleteCategories.{w, u} :=
  fun _ _ h f => ⟨(h f).1.isCocompleteCategory, (h f).2.1.isCocompleteCategory, (h f).2.2⟩

variable {S : SSet.{w + 1}} {q : SSet.uliftFunctor.{w + 2, w + 1}.obj S ⟶ CatInfty.{w + 1}}
  {L : CatObj.{w + 1}}

/-- **Functors out of a small colimit of presentable infinity-categories**: restriction along the
functor out of the elements of the diagram that gives a colimit cocone is an equivalence from the
functors that preserve small colimits, for all targets with small colimits. -/
theorem isEquivalenceBetween_of_isColimitCocone_mapCocone [Quasicategory S]
    (hS : ∀ n, Small.{w} (S.obj n))
    (hq : Subcomplex.range q ≤ presentableSubcategory.{w, w + 1})
    (hL : CoherentNerve.vertexOf (C := CatObj.{w + 1}) L ∈
      presentableSubcategory.{w, w + 1}.obj (op ⦋0⦌))
    (i : catElements q ⟶ L.carrier) (hi : InvertsTransport q i)
    (h : ∃ c : SSet.uliftFunctor.{w + 2, w + 1}.obj S ⊗ Δ[1] ⟶
        (presentableSubcategory.{w, w + 1} : SSet.{w + 2}),
      c ≫ presentableSubcategory.ι = mapCocone q i hi ∧ IsColimitCocone c ⟨_, hL⟩)
    {E : SSet.{w + 1}} (hE : IsCocompleteCategory.{w} E) :
    IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} L.carrier E)
      (cocontinuousOnValues.{w} q E) := by
  obtain ⟨_, hE⟩ := hE
  have hLP : IsPresentableCategory.{w} L.carrier := mem_edgeSubcomplex_cocontinuousEdges_iff.1 hL
  have he := CatTransfer.isClassifyingEquivalence_catElements
    (isCoCartesianFibration_catElementsProj q)
  have hj : IsFamilyColimit.{w} (catElements.proj q) i :=
    (isFamilyColimit_iff_isEquivalenceBetween he hq hLP i).2 (by
      rw [Category.id_comp]
      exact ⟨hi, (exists_isColimitCocone_mapCocone_iff hq hL i hi).1 h⟩)
  have hU := hj.isEquivalenceBetween hS fun K hK => hasColimitsOfShape_of_isCocomplete hE hK
  rwa [show {G | IsFamilyCocone.{w} _ (homOfVertex G)} = _ from Set.ext fun G =>
    (he.isFamilyCocone_iff _).trans (by
      rw [Category.id_comp]
      exact and_congr_left' (CatTransfer.invertsEdges_homOfVertex_iff G))] at hU

/-- **Small colimits of presentable infinity-categories are colimits among the infinity-categories
with small colimits.** -/
theorem exists_isColimitCocone_cocompleteCategories [Quasicategory S]
    (hS : ∀ n, Small.{w} (S.obj n))
    (hq : Subcomplex.range q ≤ presentableSubcategory.{w, w + 1})
    (hL : CoherentNerve.vertexOf (C := CatObj.{w + 1}) L ∈
      presentableSubcategory.{w, w + 1}.obj (op ⦋0⦌))
    (i : catElements q ⟶ L.carrier) (hi : InvertsTransport q i)
    (h : ∃ c : SSet.uliftFunctor.{w + 2, w + 1}.obj S ⊗ Δ[1] ⟶
        (presentableSubcategory.{w, w + 1} : SSet.{w + 2}),
      c ≫ presentableSubcategory.ι = mapCocone q i hi ∧ IsColimitCocone c ⟨_, hL⟩) :
    ∃ c : SSet.uliftFunctor.{w + 2, w + 1}.obj S ⊗ Δ[1] ⟶
        (cocompleteCategories.{w, w + 1} : SSet.{w + 2}),
      c ≫ cocompleteCategories.ι = mapCocone q i hi ∧
        IsColimitCocone c ⟨_, presentableSubcategory_le _ hL⟩ := by
  have hLP : IsPresentableCategory.{w} L.carrier := mem_edgeSubcomplex_cocontinuousEdges_iff.1 hL
  have hk := ((exists_isColimitCocone_mapCocone_iff hq hL i hi).1 h).1
  have hq' := hq.trans presentableSubcategory_le
  have hrange := (range_mapCocone_le_iff hq' hLP.isCocompleteCategory i hi).2 hk
  have hU := fun (E : SSet.{w + 1}) (hE : IsCocompleteCategory.{w} E) =>
    isEquivalenceBetween_of_isColimitCocone_mapCocone hS hq hL i hi h hE
  obtain ⟨B, rfl⟩ : ∃ B, B ≫ cocompleteCategories.ι = q := ⟨_, Subcomplex.lift_ι q hq'⟩
  exact ⟨Subcomplex.lift _ hrange, Subcomplex.lift_ι _ _,
    (isColimitCocone_iff_isEquivalenceBetween (fun E h => h) (fun E => IsCocompleteCategory.ihom)
      i hi (presentableSubcategory_le _ hL) (Subcomplex.lift_ι _ hrange)).2 hU⟩

end InfinityCat
