/-
The exchange of the entries of two matrices over an algebra in a braided category.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.BraidedProduct
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The exchange of the entries of two matrices over an algebra in a braided category

A map `T : X ⟶ A ⊗ Y` to the product of an algebra `A` with an object is a matrix over `A`.  Two
matrices have products of their entries in the two orders; these differ by the braiding if the two
successions of the matrices do, and this is an equation of maps `X' ⊗ X ⟶ A ⊗ (Y ⊗ Y')`.

## Main definitions

* `FurtherNotions.QuiverTensor.matrixEntryMap`: the entries of a matrix.
* `FurtherNotions.QuiverTensor.successionMap`: the succession of two matrices.

## Main results

* `FurtherNotions.QuiverTensor.exchanges_matrixEntryMap`: the exchange of the entries of two matrices.
* `FurtherNotions.QuiverTensor.successionMap_eq_of_exchanges`: matrices over two algebras that exchange.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj

namespace FurtherNotions.QuiverTensor

open ModuliAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The entries of a matrix `X ⟶ A ⊗ Y`. -/
def matrixEntryMap (U : C) {A X Y : C} [ExactPairing U Y] (T : X ⟶ A ⊗ Y) : X ⊗ U ⟶ A :=
  T ▷ U ≫ (α_ A Y U).hom ≫ A ◁ ε_ U Y ≫ (ρ_ A).hom

/-- The entries of a matrix after a map. -/
theorem matrixEntryMap_comp (U : C) {A B X Y : C} [ExactPairing U Y] (T : X ⟶ A ⊗ Y) (f : A ⟶ B) :
    matrixEntryMap U T ≫ f = matrixEntryMap U (T ≫ f ▷ Y) := by
  simp only [matrixEntryMap, Category.assoc, comp_whiskerRight, ← rightUnitor_naturality,
    associator_naturality_left_assoc, whisker_exchange_assoc]

variable [BraidedCategory C] {A A' Z X Y X' Y' : C}

/-- An object and its dual pass an object as their evaluation does. -/
theorem whiskerLeft_braiding_comp_evaluation (U' : C) [ExactPairing U' Y'] (W : C) :
    Y' ◁ (β_ U' W).hom ≫ (α_ Y' W U').inv ≫ (β_ Y' W).hom ▷ U' ≫ (α_ W Y' U').hom ≫
        W ◁ ε_ U' Y' =
      (α_ Y' U' W).inv ≫ ε_ U' Y' ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv := by
  have h := braiding_naturality_left (ε_ U' Y') W
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  rw [h]
  simp

/-- Two matrices in succession, the second moved across the first target. -/
def successionMap (g : A' ⊗ A ⟶ Z) (T' : X' ⟶ A' ⊗ Y') (T : X ⟶ A ⊗ Y) : X' ⊗ X ⟶ Z ⊗ (Y ⊗ Y') :=
  𝟙 _ ⊗≫ X' ◁ T ⊗≫ T' ▷ (A ⊗ Y) ⊗≫ A' ◁ (β_ Y' (A ⊗ Y)).hom ⊗≫ g ▷ (Y ⊗ Y') ⊗≫ 𝟙 _

/-- The product of the entries, from the succession of the matrices. -/
theorem matrixEntryMap_tensor_comp (U U' : C) [ExactPairing U Y] [ExactPairing U' Y']
    (g : A ⊗ A ⟶ Z) (T' : X' ⟶ A ⊗ Y') (T : X ⟶ A ⊗ Y) :
    (matrixEntryMap U' T' ⊗ₘ matrixEntryMap U T) ≫ g =
      𝟙 _ ⊗≫ X' ◁ (β_ U' X).hom ▷ U ⊗≫ successionMap g T' T ▷ (U' ⊗ U) ⊗≫
        (Z ⊗ Y) ◁ ε_ U' Y' ▷ U ⊗≫ Z ◁ ε_ U Y ⊗≫ 𝟙 _ := by
  symm
  calc _ = 𝟙 _ ⊗≫ X' ◁ ((β_ U' X).hom ≫ T ▷ U') ▷ U ⊗≫ T' ▷ ((A ⊗ Y) ⊗ U' ⊗ U) ⊗≫
        A ◁ (β_ Y' (A ⊗ Y)).hom ▷ (U' ⊗ U) ⊗≫
        (g ▷ (Y ⊗ Y' ⊗ U' ⊗ U) ≫ Z ◁ (Y ◁ (𝟙 (Y' ⊗ U' ⊗ U) ⊗≫ ε_ U' Y' ▷ U))) ⊗≫
        Z ◁ ε_ U Y ⊗≫ 𝟙 _ := by
        simp only [successionMap]; monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (U' ◁ T ≫ (β_ U' (A ⊗ Y)).hom) ▷ U ⊗≫ T' ▷ ((A ⊗ Y) ⊗ U' ⊗ U) ⊗≫
        A ◁ (β_ Y' (A ⊗ Y)).hom ▷ (U' ⊗ U) ⊗≫
        ((A ⊗ A) ◁ (Y ◁ (𝟙 (Y' ⊗ U' ⊗ U) ⊗≫ ε_ U' Y' ▷ U)) ≫ g ▷ _) ⊗≫ Z ◁ ε_ U Y ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_right, whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X' ⊗ U') ◁ T ▷ U ⊗≫ (X' ◁ ((β_ U' (A ⊗ Y)).hom ▷ U) ≫ T' ▷ _) ⊗≫
        A ◁ (β_ Y' (A ⊗ Y)).hom ▷ (U' ⊗ U) ⊗≫
        ((A ⊗ A) ◁ (Y ◁ (𝟙 (Y' ⊗ U' ⊗ U) ⊗≫ ε_ U' Y' ▷ U))) ⊗≫
        (g ▷ (Y ⊗ U) ≫ Z ◁ ε_ U Y) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ U') ◁ T ▷ U ⊗≫ (T' ▷ _ ≫ (A ⊗ Y') ◁ ((β_ U' (A ⊗ Y)).hom ▷ U)) ⊗≫
        A ◁ (β_ Y' (A ⊗ Y)).hom ▷ (U' ⊗ U) ⊗≫
        ((A ⊗ A) ◁ (Y ◁ (𝟙 (Y' ⊗ U' ⊗ U) ⊗≫ ε_ U' Y' ▷ U))) ⊗≫
        ((A ⊗ A) ◁ ε_ U Y ≫ g ▷ _) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X' ⊗ U') ◁ T ▷ U ⊗≫ T' ▷ (U' ⊗ (A ⊗ Y) ⊗ U) ⊗≫
        A ◁ (Y' ◁ (β_ U' (A ⊗ Y)).hom ≫ (α_ Y' (A ⊗ Y) U').inv ≫ (β_ Y' (A ⊗ Y)).hom ▷ U' ≫
          (α_ (A ⊗ Y) Y' U').hom ≫ (A ⊗ Y) ◁ ε_ U' Y') ▷ U ⊗≫ (A ⊗ A) ◁ ε_ U Y ⊗≫ g := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ U') ◁ T ▷ U ⊗≫ T' ▷ (U' ⊗ (A ⊗ Y) ⊗ U) ⊗≫
        A ◁ ε_ U' Y' ▷ ((A ⊗ Y) ⊗ U) ⊗≫ (A ⊗ A) ◁ ε_ U Y ⊗≫ g := by
        rw [whiskerLeft_braiding_comp_evaluation]; monoidal
    _ = (X' ⊗ U') ◁ (T ▷ U ≫ (α_ A Y U).hom) ≫
        (matrixEntryMap U' T' ▷ _ ≫ A ◁ (A ◁ ε_ U Y ≫ (ρ_ A).hom)) ≫ g := by
        simp only [matrixEntryMap]; monoidal
    _ = _ := by
        rw [← whisker_exchange, tensorHom_def', show matrixEntryMap U T = T ▷ U ≫ (α_ A Y U).hom ≫
          A ◁ ε_ U Y ≫ (ρ_ A).hom from rfl]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The succession of two matrices for the product in the other order. -/
theorem successionMap_braiding (g : A ⊗ A ⟶ Z) (T' : X' ⟶ A ⊗ Y') (T : X ⟶ A ⊗ Y) :
    successionMap ((β_ A A).hom ≫ g) T' T =
      (β_ X' X).hom ≫ 𝟙 _ ⊗≫ X ◁ T' ⊗≫ T ▷ (A ⊗ Y') ⊗≫ A ◁ (β_ A Y).inv ▷ Y' ⊗≫
        g ▷ (Y ⊗ Y') ⊗≫ 𝟙 _ := by
  symm
  calc _ = ((β_ X' X).hom ≫ (T ⊗ₘ T')) ⊗≫ A ◁ (β_ A Y).inv ▷ Y' ⊗≫ g ▷ (Y ⊗ Y') ⊗≫ 𝟙 _ := by
        rw [tensorHom_def']; monoidal
    _ = (T' ⊗ₘ T) ⊗≫ A ◁ (β_ Y' (A ⊗ Y)).hom ⊗≫ (β_ A A).hom ▷ Y ▷ Y' ⊗≫
        A ◁ ((β_ A Y).hom ≫ (β_ A Y).inv) ▷ Y' ⊗≫ g ▷ (Y ⊗ Y') ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality, braiding_tensor_left_hom, braiding_tensor_right_hom A A Y]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id, tensorHom_def', successionMap]; monoidal

/-- **The exchange of the entries of two matrices**, from the two successions of the matrices. -/
theorem exchanges_matrixEntryMap (U U' : C) [ExactPairing U Y] [ExactPairing U' Y'] [MonObj A]
    {T' : X' ⟶ A ⊗ Y'} {T : X ⟶ A ⊗ Y}
    (h : successionMap μ T' T = successionMap ((β_ A A).hom ≫ μ) T' T) :
    Exchanges (matrixEntryMap U' T') (matrixEntryMap U T) := by
  rw [Exchanges, matrixEntryMap_tensor_comp, h, ← matrixEntryMap_tensor_comp, ← Category.assoc,
    braiding_naturality, Category.assoc]

variable {B B' : C}

/-- The succession of two matrices, the first one applied first. -/
theorem successionMap_eq (g : A' ⊗ A ⟶ Z) (T' : X' ⟶ A' ⊗ Y') (T : X ⟶ A ⊗ Y) :
    successionMap g T' T = (T' ▷ X ≫ (α_ A' Y' X).hom) ≫
      A' ◁ ((β_ Y' X).hom ≫ T ▷ Y' ≫ (α_ A Y Y').hom) ≫ (α_ A' A (Y ⊗ Y')).inv ≫
        g ▷ (Y ⊗ Y') := by
  symm
  calc _ = 𝟙 _ ⊗≫ T' ▷ X ⊗≫ A' ◁ ((β_ Y' X).hom ≫ T ▷ Y') ⊗≫ g ▷ (Y ⊗ Y') ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (T' ▷ X ≫ (A' ⊗ Y') ◁ T) ⊗≫ A' ◁ (β_ Y' (A ⊗ Y)).hom ⊗≫ g ▷ (Y ⊗ Y') ⊗≫
        𝟙 _ := by
        rw [← braiding_naturality_right]; monoidal
    _ = _ := by
        rw [← whisker_exchange, successionMap]; monoidal

/-- The same for the product in the other order. -/
theorem successionMap_braiding_eq (g : A ⊗ A ⟶ Z) (T' : X' ⟶ A ⊗ Y') (T : X ⟶ A ⊗ Y) :
    successionMap ((β_ A A).hom ≫ g) T' T = (β_ X' X).hom ≫ (T ▷ X' ≫ (α_ A Y X').hom) ≫
      A ◁ ((β_ X' Y).inv ≫ (T' ▷ Y ≫ (α_ A Y' Y).hom) ≫ A ◁ (β_ Y' Y).hom) ≫
        (α_ A A (Y ⊗ Y')).inv ≫ g ▷ (Y ⊗ Y') := by
  have h : Y ◁ T' ≫ (α_ Y A Y').inv ≫ (β_ A Y).inv ▷ Y' =
      (β_ X' Y).inv ≫ T' ▷ Y ≫ (α_ A Y' Y).hom ≫ A ◁ (β_ Y' Y).hom ≫ (α_ A Y Y').inv := by
    rw [Iso.eq_inv_comp, ← braiding_naturality_left_assoc, braiding_tensor_left_hom]
    simp
  rw [successionMap_braiding]
  congr 1
  symm
  calc _ = 𝟙 _ ⊗≫ T ▷ X' ⊗≫ A ◁ ((β_ X' Y).inv ≫ T' ▷ Y ≫ (α_ A Y' Y).hom ≫ A ◁ (β_ Y' Y).hom ≫
        (α_ A Y Y').inv) ⊗≫ g ▷ (Y ⊗ Y') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (T ▷ X' ≫ (A ⊗ Y) ◁ T') ⊗≫ A ◁ (β_ A Y).inv ▷ Y' ⊗≫ g ▷ (Y ⊗ Y') ⊗≫ 𝟙 _ := by
        rw [← h]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; monoidal

/-- The succession of two matrices over algebras mapped to a third. -/
theorem successionMap_comp (a' : A' ⟶ B') (a : A ⟶ B) (g : B' ⊗ B ⟶ Z) (T' : X' ⟶ A' ⊗ Y')
    (T : X ⟶ A ⊗ Y) :
    successionMap g (T' ≫ a' ▷ Y') (T ≫ a ▷ Y) = successionMap ((a' ⊗ₘ a) ≫ g) T' T := by
  rw [successionMap_eq, successionMap_eq, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ T' ▷ X ⊗≫ (a' ▷ (Y' ⊗ X) ≫ B' ◁ ((β_ Y' X).hom ≫ T ▷ Y')) ⊗≫
        B' ◁ a ▷ (Y ⊗ Y') ⊗≫ g ▷ (Y ⊗ Y') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [← whisker_exchange]; monoidal

/-- If two maps of algebras exchange, then so do matrices over the two algebras. -/
theorem successionMap_eq_of_exchanges [MonObj B] {a' : A' ⟶ B} {a : A ⟶ B} (h : Exchanges a' a)
    (T' : X' ⟶ A' ⊗ Y') (T : X ⟶ A ⊗ Y) :
    successionMap μ (T' ≫ a' ▷ Y') (T ≫ a ▷ Y) =
      successionMap ((β_ B B).hom ≫ μ) (T' ≫ a' ▷ Y') (T ≫ a ▷ Y) := by
  rw [successionMap_comp, successionMap_comp, h.eq, braiding_naturality_assoc]

end FurtherNotions.QuiverTensor
