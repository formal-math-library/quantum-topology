/-
Single cells over a 1-morphism between two half-braidings.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding

/-!
# Single cells over a 1-morphism

The cells over a 1-morphism `f : a ⟶ a'` that make it a 1-morphism between half-braidings come as a
family, which is natural and monoidal. Here these laws are stated for single cells.

## Main definitions

* `FurtherProofs.EmergentFermions.CellAt`: the cells over `f` at one object.
* `FurtherProofs.EmergentFermions.CellsCommute`: two cells commute with a 1-morphism.
* `FurtherProofs.EmergentFermions.CellsPaste`: a cell at a tensor product is pasted from the cells
  at the factors.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a a' : D}

/-- A cell over a 1-morphism, at one object. -/
abbrev CellAt (h : BraidFamily S a) (h' : BraidFamily S a') (f : a ⟶ a') (x : D) :=
  S.tensorHom f (𝟙 x) ≫ h' x ≅ h x ≫ S.tensorHom (𝟙 x) f

/-- Two cells over a 1-morphism commute with the naturality squares at `g`. -/
def CellsCommute {h : BraidFamily S a} {h' : BraidFamily S a'} (n : FamilySquares S h)
    (n' : FamilySquares S h') {f : a ⟶ a'} {x x' : D} (g : x ⟶ x') (γ : CellAt h h' f x)
    (γ' : CellAt h h' f x') : Prop :=
  S.tensorHom (𝟙 a) g ◁ γ'.hom ≫ (pasteNat (n g) (S.tensorInterchange g f)).hom =
    (pasteNat (S.tensorInterchange f g).symm (n' g)).hom ≫ γ.hom ▷ S.tensorHom g (𝟙 a')

/-- A cell at a tensor product is pasted from the cells at the factors. -/
def CellsPaste {h : BraidFamily S a} {h' : BraidFamily S a'} (R : ∀ x y, MonoidalityCell S h x y)
    (R' : ∀ x y, MonoidalityCell S h' x y) {f : a ⟶ a'} {x y : D} (γ : CellAt h h' f x)
    (δ : CellAt h h' f y) (ε : CellAt h h' f (S.tensorObj x y)) : Prop :=
  S.tensorHom (S.tensorHom f (𝟙 x)) (𝟙 y) ◁ (R' x y).hom ≫
      (pasteNat (S.tensorNat γ (idNat (𝟙 y)))
        (pasteNat (S.assocNat (𝟙 x) f (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) δ))).hom =
    (pasteNat (S.assocNat f (𝟙 x) (𝟙 y))
        (pasteNat (whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)) _ ≪≫ ε ≪≫
          whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f)))
          (S.assocNat (𝟙 x) (𝟙 y) f))).hom ≫
      (R x y).hom ▷ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) f)

end FurtherProofs.EmergentFermions
