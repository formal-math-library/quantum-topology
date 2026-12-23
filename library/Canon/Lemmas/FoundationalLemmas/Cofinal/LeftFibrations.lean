import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver

/-!
# Right cofinal maps, tested on left fibrations

A map is right cofinal exactly when restriction along it is a homotopy equivalence on the sections
of every left fibration over its target.

## Main results

* `FoundationalLemmas.Cofinal.isRightCofinal_iff_leftFibrations`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FoundationalLemmas.Cofinal

variable {S T X : SSet.{u}}

/-- An isomorphism over the base does not change whether restriction is a homotopy equivalence. -/
theorem isHomotopyEquivalence_restrict_of_iso {p : S ⟶ T} {Y : SSet.{u}} {q : X ⟶ T}
    {r : Y ⟶ T} (e : X ≅ Y) (he : e.hom ≫ r = q)
    (h : IsHomotopyEquivalence (mapOver.restrict p r)) :
    IsHomotopyEquivalence (mapOver.restrict p q) := by
  let c : ∀ {Z : SSet.{u}} (z : Z ⟶ T), mapOver z r ≅ mapOver z q := fun z =>
    { hom := mapOver.postcomp z e.inv (by rw [← he, e.inv_hom_id_assoc])
      inv := mapOver.postcomp z e.hom he
      hom_inv_id := (mapOver.postcomp_comp _ _ _ _ _).trans (mapOver.postcomp_id _ _ _ e.inv_hom_id)
      inv_hom_id := (mapOver.postcomp_comp _ _ _ _ _).trans
        (mapOver.postcomp_id _ _ _ e.hom_inv_id) }
  refine h.of_arrow_iso (c (𝟙 T)) (c p) ?_
  ext n x
  exact Subtype.ext (Category.assoc _ _ _)

/-- A map `p : S ⟶ T` is right cofinal exactly when, for every left fibration `q : X ⟶ T`,
restriction along `p` is a homotopy equivalence from the sections of `q` to the maps `S ⟶ X`
over `T`. -/
theorem isRightCofinal_iff_leftFibrations (p : S ⟶ T) :
    IsRightCofinal p ↔ ∀ (X : SSet.{u}) (q : X ⟶ T), SSet.leftFibrations q →
      IsHomotopyEquivalence (mapOver.restrict p q) := by
  refine ⟨fun h X q hq => h.isHomotopyEquivalence_restrict hq, fun h Y r hr => ?_⟩
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  let d : Y ≅ Y.op.op := (opFunctorCompOpFunctorIso.app Y).symm
  obtain ⟨q, hq⟩ : ∃ q : Y.op ⟶ T, d.hom ≫ opFunctor.map q = r := by
    refine ⟨opFunctor.preimage (d.inv ≫ r), ?_⟩
    rw [Functor.map_preimage, d.hom_inv_id_assoc]
  refine isHomotopyEquivalence_restrict_of_iso (r := opFunctor.map q) d hq ?_
  have hl : SSet.leftFibrations q := by
    have e : opFunctor.map r ≫ (opFunctorCompOpFunctorIso.app T).hom = q := by
      have hd : opFunctor.map d.hom = (opFunctorCompOpFunctorIso.app Y.op).inv := rfl
      rw [← hq, Functor.map_comp, Category.assoc, hd]
      exact (Iso.inv_comp_eq _).2 (opFunctorCompOpFunctorIso.hom.naturality q)
    have : SSet.leftFibrations.{u}.IsStableUnderBaseChange :=
      MorphismProperty.rlp_isStableUnderBaseChange _
    rw [← e]
    exact (MorphismProperty.cancel_right_of_respectsIso SSet.leftFibrations _ _).2
      hr.leftFibrations_opFunctor
  have := hl.kanComplex_mapOver (𝟙 T)
  have := hl.kanComplex_mapOver p
  obtain ⟨φ, hφ⟩ := exists_mapOverOpIso (𝟙 T) q (opFunctor.map_id T)
  obtain ⟨ψ, hψ⟩ := exists_mapOverOpIso p q rfl
  refine (isHomotopyEquivalence_op (h _ _ hl)).of_arrow_iso φ ψ ?_
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ,
    reassoc_of% (whiskerLeft_opTensor (K := S)), ← Functor.map_comp,
    mapOver.whiskerLeft_restrict_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_restrict_ev, whisker_exchange_assoc]
  erw [hφ]
  rfl

end FoundationalLemmas.Cofinal
