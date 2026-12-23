import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Invertible objects

Tensoring with an invertible object is an equivalence, and the dual of the object is its inverse. In
a braided category the double braiding of two invertible objects is trivial when the braidings with
themselves of the two objects and of their tensor product are.

## Main results

* `FurtherNotions.isEquivalence_tensorLeft`, `FurtherNotions.isEquivalence_tensorRight`: the equivalences.
* `FurtherNotions.nonempty_rightDual_iso`: the dual.
* `FurtherNotions.braiding_braiding_of_self_braiding`: the double braiding.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- Tensoring with an invertible object from the left is an equivalence. -/
theorem isEquivalence_tensorLeft (e : X ⊗ Y ≅ 𝟙_ C) (e' : Y ⊗ X ≅ 𝟙_ C) :
    (tensorLeft X).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
    ((leftUnitorNatIso C).symm ≪≫ (curriedTensor C).mapIso e'.symm ≪≫ tensorLeftTensor _ _)
    ((tensorLeftTensor _ _).symm ≪≫ (curriedTensor C).mapIso e ≪≫
      leftUnitorNatIso C)).isEquivalence_functor

/-- Tensoring with an invertible object from the right is an equivalence. -/
theorem isEquivalence_tensorRight (e : X ⊗ Y ≅ 𝟙_ C) (e' : Y ⊗ X ≅ 𝟙_ C) :
    (tensorRight X).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (tensorRight X) (tensorRight Y)
    ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso e.symm ≪≫ tensorRightTensor _ _)
    ((tensorRightTensor _ _).symm ≪≫ (tensoringRight C).mapIso e' ≪≫
      rightUnitorNatIso C)).isEquivalence_functor

/-- The dual of an invertible object is its inverse. -/
theorem nonempty_rightDual_iso [HasRightDual X] (e : X ⊗ Y ≅ 𝟙_ C) (e' : Y ⊗ X ≅ 𝟙_ C) :
    Nonempty ((Xᘁ : C) ≅ Y) := by
  have := isEquivalence_tensorLeft e e'
  let h := tensorLeftAdjunction X (Xᘁ : C)
  let e1 : (Xᘁ : C) ⊗ X ≅ 𝟙_ C := whiskerLeftIso _ (ρ_ X).symm ≪≫ asIso (h.counit.app (𝟙_ C))
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ e.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e1 Y ≪≫ λ_ Y⟩

/-- Two objects with which tensoring is faithful have a trivial double braiding when their braidings
with themselves are trivial, and so is that of their tensor product. -/
theorem braiding_braiding_of_self_braiding [BraidedCategory C] [(tensorLeft X).Faithful]
    [(tensorRight Y).Faithful] (hX : (β_ X X).hom = 𝟙 (X ⊗ X)) (hY : (β_ Y Y).hom = 𝟙 (Y ⊗ Y))
    (hXY : (β_ (X ⊗ Y) (X ⊗ Y)).hom = 𝟙 ((X ⊗ Y) ⊗ X ⊗ Y)) :
    (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) := by
  have h : (β_ (X ⊗ Y) (X ⊗ Y)).hom = (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫
      ((β_ Y X).hom ≫ (β_ X Y).hom) ▷ Y ≫ (α_ Y X Y).hom) ≫ (α_ X Y (X ⊗ Y)).inv := by
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
      BraidedCategory.braiding_tensor_right_hom, hX, hY]
    monoidal
  have conj {V W : C} (e : V ≅ W) {f : W ⟶ W} (h : e.hom ≫ f ≫ e.inv = 𝟙 V) : f = 𝟙 W := by
    simpa using congrArg (fun g => e.inv ≫ g ≫ e.hom) h
  have h1 := conj (α_ X Y (X ⊗ Y)) (h.symm.trans hXY)
  have h2 := conj (α_ Y X Y).symm ((tensorLeft X).map_injective
    (h1.trans (MonoidalCategory.whiskerLeft_id _ _).symm))
  exact (tensorRight Y).map_injective (h2.trans (id_whiskerRight _ _).symm)

end FurtherNotions
