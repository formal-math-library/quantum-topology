import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Charts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses

/-!
# Duals and smooth inverse images for projective systems

The duals of complexes of projective systems commute with a smooth inverse image, if the sheaves of
maps between complexes of sheaves on the charts do.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_dualHomology_iso`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Two contravariant functors that a functor commutes with, in equivalent categories. -/
def compOpIso {B D D' A A' C C' P P' : Type*} [Category* B] [Category* D] [Category* D']
    [Category* A] [Category* A'] [Category* C] [Category* C'] [Category* P] [Category* P']
    (G : B ⥤ D) {J : D ⥤ P} {T : P ⥤ D} (e : J ⋙ T ≅ 𝟭 D) {H : Dᵒᵖ ⥤ A} {M : Pᵒᵖ ⥤ C} {t : C ⥤ A}
    (i : T.op ⋙ H ≅ M ⋙ t) {f : C ⥤ C'} {t' : C' ⥤ A'} {g : A ⥤ A'} (s : f ⋙ t' ≅ t ⋙ g)
    {T' : P' ⥤ D'} {f' : P ⥤ P'} {g' : D ⥤ D'} (s' : f' ⋙ T' ≅ T ⋙ g') {H' : D'ᵒᵖ ⥤ A'}
    {M' M'' : P'ᵒᵖ ⥤ C'} (i' : T'.op ⋙ H' ≅ M'' ⋙ t') (m : M' ≅ M'')
    (h : (G ⋙ J).op ⋙ M ⋙ f ≅ (G ⋙ J ⋙ f').op ⋙ M') : G.op ⋙ H ⋙ g ≅ (G ⋙ g').op ⋙ H' :=
  Functor.isoWhiskerRight (NatIso.op (Functor.isoWhiskerLeft G e)) (H ⋙ g) ≪≫
    Functor.isoWhiskerLeft (G ⋙ J).op (Functor.isoWhiskerRight i g ≪≫
      Functor.isoWhiskerLeft M s.symm) ≪≫ Functor.isoWhiskerRight h t' ≪≫
    Functor.isoWhiskerLeft (G ⋙ J ⋙ f').op (Functor.isoWhiskerRight m t' ≪≫ i'.symm) ≪≫
    Functor.isoWhiskerRight (NatIso.op (Functor.isoWhiskerLeft (G ⋙ J) s'.symm)) H' ≪≫
    Functor.isoWhiskerRight (NatIso.op (Functor.isoWhiskerLeft G
      (Functor.isoWhiskerRight e.symm g'))) H'

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {φ : Map S T} (hφ : φ.IsSmooth) {ℓ : ℕ}

/-- The derived inverse image of the constant system on the charts. -/
def inverseImageTargetIso (j : ℤ) :
    (QuotientStack.inverseImage hφ R).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅))⟦j⟧) ≅
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅))⟦j⟧ :=
  ((QuotientStack.inverseImage hφ R).mapDerivedPlus.commShiftIso j).app _ ≪≫
    (shiftFunctor _ j).mapIso ((singlePlusIso (QuotientStack.inverseImage hφ R)).app _ ≪≫
      (Plus.singleFunctor _ 0).mapIso (locallyConstantIso hφ 1 fun p ↦
        (locus_empty _).trans (locus_empty p).symm))

/-- The duals of complexes of projective systems commute with a smooth inverse image, if the sheaves
of maps between complexes of sheaves on the charts do. -/
theorem nonempty_dualHomology_iso {B : Type*} [Category* B] (G : B ⥤ Plus (WeilSystem T F R))
    (j : ℤ) (h : ∀ L : Plus (Charts.WeilSheaf T F R), Nonempty
      ((G ⋙ (toSystem T F R).inv.mapDerivedPlus).op ⋙ (sheafMaps (etaleTopology T F) R).obj L ⋙
        QuotientStack.inverseImage hφ R ≅
          (G ⋙ (toSystem T F R).inv.mapDerivedPlus ⋙
            (QuotientStack.inverseImage hφ R).mapDerivedPlus).op ⋙
              (sheafMaps (etaleTopology S F) R).obj
                ((QuotientStack.inverseImage hφ R).mapDerivedPlus.obj L))) :
    Nonempty (G.op ⋙ Weil.dualHomology T F R ℓ j ⋙ Weil.inverseImage F hφ R ≅
      (G ⋙ (Weil.inverseImage F hφ R).mapDerivedPlus).op ⋙ Weil.dualHomology S F R ℓ j) := by
  let t := toSystem T F R
  have : PreservesFiniteLimits (t.inv ⋙ t) := inferInstance
  have : PreservesFiniteColimits (t.inv ⋙ t) := inferInstance
  exact ⟨compOpIso G ((t.inv.mapDerivedPlusComp t).symm ≪≫
      NatIso.mapDerivedPlus t.asEquivalence.counitIso ≪≫ Functor.mapDerivedPlusId _)
    Weil.nonempty_toSystem_dualHomology_iso.some (inverseImageSystemIso F hφ R)
    (Functor.mapDerivedPlusSquare _ _ _ _ (inverseImageSystemIso F hφ R))
    Weil.nonempty_toSystem_dualHomology_iso.some
    ((sheafMaps (etaleTopology S F) R).mapIso (inverseImageTargetIso hφ j)) (h _).some⟩

end FurtherNotions.WebsterWilliamson
