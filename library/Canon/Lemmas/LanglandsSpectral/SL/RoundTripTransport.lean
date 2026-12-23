import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Round trips along equivalences of categories

An isomorphism of the round trip of two adjunctions with the identity passes along equivalences
of the three categories that commute with the left adjoint of the one and the right adjoint of
the other.

## Main results

* `LanglandsSpectral.exists_roundTrip_transport`: the transport.
-/

open CategoryTheory

namespace LanglandsSpectral

variable {A B D A₀ B₀ D₀ : Type*} [Category* A] [Category* B] [Category* D] [Category* A₀]
  [Category* B₀] [Category* D₀]

/-- **Round trips that are the identity, transported along equivalences.** -/
theorem exists_roundTrip_transport (eA : A₀ ⥤ A) [eA.IsEquivalence] (eB : B₀ ⥤ B)
    [eB.IsEquivalence] (eD : D₀ ⥤ D) [eD.IsEquivalence] {F : A ⥤ B} {G : B ⥤ A} (a : F ⊣ G)
    {push : B ⥤ D} {pull : D ⥤ B} (b : push ⊣ pull) (i : (pull ⋙ G) ⋙ (F ⋙ push) ≅ 𝟭 D)
    {F₀ : A₀ ⥤ B₀} (iF : eA ⋙ F ≅ F₀ ⋙ eB) {pull₀ : D₀ ⥤ B₀}
    (iP : eD ⋙ pull ≅ pull₀ ⋙ eB) :
    ∃ (G₀ : B₀ ⥤ A₀) (_ : F₀ ⊣ G₀) (push₀ : B₀ ⥤ D₀) (_ : push₀ ⊣ pull₀),
      Nonempty ((pull₀ ⋙ G₀) ⋙ (F₀ ⋙ push₀) ≅ 𝟭 D₀) := by
  let EA := eA.asEquivalence
  let EB := eB.asEquivalence
  let ED := eD.asEquivalence
  let cF : F₀ ⋙ eB ⋙ EB.inverse ≅ F₀ :=
    Functor.isoWhiskerLeft F₀ EB.unitIso.symm ≪≫ F₀.rightUnitor
  let cP : pull₀ ⋙ eB ⋙ EB.inverse ≅ pull₀ :=
    Functor.isoWhiskerLeft pull₀ EB.unitIso.symm ≪≫ pull₀.rightUnitor
  let hPG : pull₀ ⋙ (eB ⋙ G) ⋙ EA.inverse ≅ eD ⋙ (pull ⋙ G) ⋙ EA.inverse :=
    (Functor.isoWhiskerLeft pull₀ (Functor.associator eB G EA.inverse)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight iP.symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft eD (Functor.associator _ _ _).symm
  let hFP : F₀ ⋙ (eB ⋙ push) ⋙ ED.inverse ≅ eA ⋙ (F ⋙ push) ⋙ ED.inverse :=
    (Functor.isoWhiskerLeft F₀ (Functor.associator eB push ED.inverse)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight iF.symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft eA (Functor.associator _ _ _).symm
  refine ⟨(eB ⋙ G) ⋙ EA.inverse, (EA.toAdjunction.comp (a.comp EB.symm.toAdjunction)).ofNatIsoLeft
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight iF _ ≪≫
        Functor.associator _ _ _ ≪≫ cF),
    (eB ⋙ push) ⋙ ED.inverse, ((EB.toAdjunction.comp b).comp ED.symm.toAdjunction).ofNatIsoRight
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight iP _ ≪≫
        Functor.associator _ _ _ ≪≫ cP), ⟨?_⟩⟩
  exact Functor.isoWhiskerRight hPG _ ≪≫ Functor.isoWhiskerLeft _ hFP ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft eD (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (pull ⋙ G) ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight EA.counitIso _ ≪≫ Functor.leftUnitor _) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫
        Functor.leftUnitor _) ≪≫ ED.unitIso.symm

end LanglandsSpectral
