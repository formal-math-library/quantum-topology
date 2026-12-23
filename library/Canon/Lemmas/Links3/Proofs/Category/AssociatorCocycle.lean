import Canon.Other.Proofs.Lemmas.Category.Rigidity.Cocycle
import Canon.Published3.Category.AssociatorCocycle
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# First order deformations of the associator

In the proofs the cochains of a monoidal category are families of morphisms, natural in each
argument.  They are the same data as the natural transformations of the official definitions, and
then the cocycles are the same.  The coboundary of a natural endomorphism of the tensor product has
the opposite sign.

## Main definitions

* `Published3.Links.AssociatorCocycle.tripleEquiv`, `Published3.Links.AssociatorCocycle.pairEquiv`:
  the natural families and the natural transformations correspond, with the same components.

## Main results

* `Published3.Links.AssociatorCocycle.isAssociatorCocycle_iff`: the cocycles agree.
* `Published3.Links.AssociatorCocycle.associatorCoboundary_eq`: the coboundary of a family in the
  proofs is the official coboundary of its negative.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.AssociatorCocycle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Cochains of degree three.**  The natural families of morphisms from `(X ⊗ Y) ⊗ Z` to
`X ⊗ (Y ⊗ Z)` are the natural transformations between these two functors of `X`, `Y` and `Z`. -/
def tripleEquiv : {f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) // Canon.IsNaturalTriple f} ≃
    (leftAssocTensor C ⟶ rightAssocTensor C) where
  toFun f := { app := fun (X, Y, Z) => f.1 X Y Z, naturality := fun _ _ g => f.2 g.1 g.2.1 g.2.2 }
  invFun a := ⟨AssociatorDeformation.component a, fun {X X' Y Y' Z Z'} f g h =>
    a.naturality (X := (X, Y, Z)) (Y := (X', Y', Z')) (f, g, h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Cochains of degree two.**  The natural families of endomorphisms of `X ⊗ Y` are the natural
endomorphisms of the tensor product. -/
def pairEquiv : {g : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y // Canon.IsNaturalPair g} ≃
    (tensor C ⟶ tensor C) where
  toFun g := { app := fun (X, Y) => g.1 X Y, naturality := fun _ _ f => g.2 f.1 f.2 }
  invFun φ := ⟨AssociatorDeformation.tensorComponent φ, fun {X X' Y Y'} f g =>
    φ.naturality (X := (X, Y)) (Y := (X', Y')) (f, g)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Preadditive C]

/-- **Cocycles.**  A natural family of morphisms is a cocycle in the proofs exactly when the natural
transformation that it is, is one in the official sense. -/
theorem isAssociatorCocycle_iff
    (f : {f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) // Canon.IsNaturalTriple f}) :
    Canon.IsAssociatorCocycle f.1 ↔ AssociatorDeformation.IsCocycle (tripleEquiv f) :=
  Iff.rfl

/-- **Coboundaries.**  The coboundary of a natural family of endomorphisms of `X ⊗ Y` in the proofs
is the official coboundary with the opposite sign, that is, the official coboundary of the negative
of the family. -/
theorem associatorCoboundary_eq [MonoidalPreadditive C]
    (g : {g : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y // Canon.IsNaturalPair g}) :
    Canon.associatorCoboundary g.1 =
      AssociatorDeformation.component (AssociatorDeformation.coboundary (-pairEquiv g)) := by
  funext X Y Z
  change _ = (α_ X Y Z).hom ≫ X ◁ (-g.1 Y Z) - (-g.1 (X ⊗ Y) Z) ≫ (α_ X Y Z).hom +
    (α_ X Y Z).hom ≫ (-g.1 X (Y ⊗ Z)) - (-g.1 X Y) ▷ Z ≫ (α_ X Y Z).hom
  have hl : X ◁ (-g.1 Y Z) = -(X ◁ g.1 Y Z) := (tensorLeft X).map_neg
  have hr : (-g.1 X Y) ▷ Z = -(g.1 X Y ▷ Z) := (tensorRight Z).map_neg
  rw [hl, hr, Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_neg,
    Preadditive.neg_comp, Canon.associatorCoboundary]
  abel

end Published3.Links.AssociatorCocycle
