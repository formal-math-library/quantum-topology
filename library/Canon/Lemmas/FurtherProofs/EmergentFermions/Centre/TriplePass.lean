/-
Three half-braided objects are brought into the opposite order in two ways.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingCompatible

/-!
# Passing two objects in two orders

Let the objects `a` and `c` of a monoidal bicategory have half-braidings. There are two ways from
`a ⊗ (c ⊗ x)` to `x ⊗ (c ⊗ a)`: first `c` passes `x` and then `a` passes `x ⊗ c`, or first `a`
passes `c` and then `c ⊗ a` passes `x` by its composite half-braiding. They agree by the naturality
and the monoidality of the half-braiding of `a`. We show that this comparison is natural in the
three objects.

* `FurtherProofs.EmergentFermions.triplePass`: the comparison.
* `FurtherProofs.EmergentFermions.triplePass_squareComm`: its naturality.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C]

/-- Two objects with half-braidings pass a third object and each other, in two orders. -/
def triplePass {S : TensorAssociator C} {a c : C} {h : BraidFamily S a} (n : FamilySquares S h)
    (Rh : ∀ x y, MonoidalityCell S h x y) (l : BraidFamily S c) (x : C) :
    S.tensorHom (𝟙 a) (l x) ≫ h (S.tensorObj x c) ≫ S.assocApp x c a ≅
      S.assocInvApp a c x ≫ S.tensorHom (h c) (𝟙 x) ≫ tensorFamily l h x :=
  show S.tensorHom (𝟙 a) (l x) ≫ h (S.tensorObj x c) ≫ S.assocApp x c a ≅
      S.assocInvApp a c x ≫ S.tensorHom (h c) (𝟙 x) ≫ S.assocApp c a x ≫
        S.tensorHom (𝟙 c) (h x) ≫ S.assocInvApp c x a ≫ S.tensorHom (l x) (𝟙 a) ≫
          S.assocApp x c a from
  Iso.refl _ ≪⊗≫
    whiskerRightIso (n (l x)) (S.assocApp x c a) ≪⊗≫
    whiskerRightIso (S.assocCounitIso a c x).symm
      (h (S.tensorObj c x) ≫ S.tensorHom (l x) (𝟙 a) ≫ S.assocApp x c a) ≪⊗≫
    whiskerLeftIso (S.assocInvApp a c x ≫ S.assocApp a c x ≫ h (S.tensorObj c x))
      (whiskerRightIso (S.assocUnitIso c x a)
        (S.tensorHom (l x) (𝟙 a) ≫ S.assocApp x c a)) ≪⊗≫
    whiskerLeftIso (S.assocInvApp a c x) (whiskerRightIso (Rh c x)
      (S.assocInvApp c x a ≫ S.tensorHom (l x) (𝟙 a) ≫ S.assocApp x c a)) ≪⊗≫
    Iso.refl _

variable {MC : MonoidalBicategory C} {a a' : C} {h : TwoHalfBraiding MC a}
  {h' : TwoHalfBraiding MC a'}

/-- The comparison of the two orders is natural in the three objects. -/
theorem triplePass_squareComm (p : TwoHalfBraiding.Hom h h') {c c' x x' : C}
    {l : BraidFamily MC.toTensorAssociator c} {l' : BraidFamily MC.toTensorAssociator c'}
    {r : c ⟶ c'} {g : x ⟶ x'}
    (υ : MC.tensorHom r g ≫ l' x' ≅ l x ≫ MC.tensorHom g r) :
    SquareComm
      (CategoryTheory.Bicategory.pasteNat (MC.tensorNat (idNat p.hom) υ)
        (CategoryTheory.Bicategory.pasteNat (crossSquare h.squares p.cell (MC.tensorHom g r))
          (MC.assocNat g r p.hom)))
      (CategoryTheory.Bicategory.pasteNat (MC.assocInvNat p.hom r g)
        (CategoryTheory.Bicategory.pasteNat
          (MC.tensorNat (crossSquare h.squares p.cell r) (idNat g))
          (tensorSquare υ (crossSquare h.squares p.cell g))))
      (triplePass h.squares h.monoidality l x).hom
      (triplePass h'.squares h'.monoidality l' x').hom := by
  simp only [triplePass, tensorFamily, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact MC.assocUnitIso_inv_squareComm _ _ _
    | with_reducible exact MC.assocUnitIso_squareComm _ _ _
    | with_reducible exact MC.assocCounitIso_squareComm _ _ _
    | with_reducible exact MC.assocCounitIso_inv_squareComm _ _ _
    | with_reducible exact monoidality_crossSquare p _ _
    | with_reducible exact (monoidality_crossSquare p _ _).inv _ _
    | with_reducible exact squares_squareComm p.natural _

end FurtherProofs.EmergentFermions

end
