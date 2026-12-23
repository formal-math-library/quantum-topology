import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.EquivalenceInvariance
import Canon.Lemmas.LanglandsSpectral.SL.SectionRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TowerAffine

/-!
# Sections of a pulled back target are mapping objects

For objects `N`, `W` over `K`, sections over the family `N` of the pullback of `W` along `N` are
the maps from `N` to `W`: the mapping object.  Restriction of such sections to a part of the family
is precomposition, so it is affine when precomposition is.

## Main definitions and results

* `LanglandsSpectral.sectionsIso`: the comparison.
* `LanglandsSpectral.isAffineMorphism_restrictEnds_of_precomp`: affineness of restriction.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {K : SSet.{u}} {N N' W : Over K} {E E' : SSet.{u}} {i : E ⟶ W.left} {e : E ⟶ N.left}

/-- Sections over `N` of the pullback of `W` are the maps from `N` to `W`. -/
def sectionsIso (sq : IsPullback i e W.hom N.hom) :
    endsPushforward N.hom e ≅ mappingFibration N W where
  hom := ofAdjunct (Over.homMk (endsPushforward.adjunctMap (𝟙 _) ≫ i) (by
    rw [Category.assoc, sq.w, ← Category.assoc, endsPushforward.adjunctMap_comp]
    rfl))
  inv := endsPushforward.lift _
    (sq.lift (adjunctMap (𝟙 _)) (tripleEnd _ N.hom) ((adjunctMap_hom _).trans rfl))
    (sq.lift_snd _ _ _)
  hom_inv_id := by
    refine endsPushforward.hom_ext (sq.hom_ext ?_ ?_)
    · rw [endsPushforward.adjunctMap_naturality, endsPushforward.adjunctMap_lift, Category.assoc,
        sq.lift_fst, ← adjunctMap_comp, Category.comp_id, adjunctMap_ofAdjunct]
      rfl
    · rw [endsPushforward.adjunctMap_comp, endsPushforward.adjunctMap_comp]
  inv_hom_id := by
    refine hom_ext_adjunctMap ?_
    rw [adjunctMap_comp, adjunctMap_ofAdjunct]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← endsPushforward.adjunctMap_naturality, Category.comp_id, endsPushforward.adjunctMap_lift,
      sq.lift_fst]

/-- A family of sections as a map from the family, on triples. -/
theorem adjunctMap_sectionsIso (sq : IsPullback i e W.hom N.hom) {T : Over K}
    (f : T ⟶ endsPushforward N.hom e) :
    adjunctMap (f ≫ (sectionsIso sq).hom) = endsPushforward.adjunctMap f ≫ i := by
  rw [sectionsIso, adjunctMap_comp, adjunctMap_ofAdjunct]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [← endsPushforward.adjunctMap_naturality, Category.comp_id]

variable {i' : E' ⟶ W.left} {e' : E' ⟶ N'.left} {iE : E' ⟶ E} {j : N' ⟶ N}

/-- Restriction of sections is precomposition. -/
theorem restrictEnds_sectionsIso (sq : IsPullback i e W.hom N.hom)
    (sq' : IsPullback i' e' W.hom N'.hom) (sj : IsPullback iE e' e j.left) (hi : iE ≫ i = i') :
    restrictEnds (Over.w j) sj ≫ (sectionsIso sq').hom = (sectionsIso sq).hom ≫ precomp j W := by
  refine hom_ext_adjunctMap ?_
  rw [adjunctMap_sectionsIso, adjunctMap_precomp, ← Category.id_comp (sectionsIso sq).hom,
    adjunctMap_sectionsIso, ← hi, ← Category.assoc, ← Category.id_comp (restrictEnds _ _),
    adjunctMap_restrictEnds, Category.assoc]

/-- **Restriction of sections is affine when precomposition is.** -/
theorem isAffineMorphism_restrictEnds_of_precomp [SSet.Quasicategory K]
    (hW : SSet.leftFibrations W.hom) (sq : IsPullback i e W.hom N.hom)
    (sq' : IsPullback i' e' W.hom N'.hom) (sj : IsPullback iE e' e j.left) (hi : iE ≫ i = i')
    (h : IsAffineMorphism (precomp j W).left) :
    IsAffineMorphism (restrictEnds (Over.w j) sj).left := by
  have he := endsPushforward.leftFibrations_hom (z := N.hom)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hW)
  have he' := endsPushforward.leftFibrations_hom (z := N'.hom)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq' hW)
  have := quasicategory_of_leftFibrations he
  have := quasicategory_of_leftFibrations he'
  have := quasicategory_of_leftFibrations (leftFibrations_hom (N := N) hW)
  have := quasicategory_of_leftFibrations (leftFibrations_hom (N := N') hW)
  have e₁ : InfinityCat.IsEquivalence (sectionsIso sq).hom.left :=
    have : IsIso (sectionsIso sq).hom.left := ((Over.forget K).mapIso (sectionsIso sq)).isIso_hom
    isEquivalence_of_isIso _
  have e₂ : InfinityCat.IsEquivalence (sectionsIso sq').hom.left :=
    have : IsIso (sectionsIso sq').hom.left :=
      ((Over.forget K).mapIso (sectionsIso sq')).isIso_hom
    isEquivalence_of_isIso _
  refine IsAffineMorphism.of_comp_isEquivalence ?_ e₂
  rw [← Over.comp_left, restrictEnds_sectionsIso sq sq' sj hi, Over.comp_left]
  exact (isAffineMorphism_of_isEquivalence e₁).comp h

end LanglandsSpectral

end
