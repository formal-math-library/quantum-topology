/-
Coherence of the interchange of a braided monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Coherence of the interchange

The interchange `(y ⊗ b) ⊗ (x ⊗ a) ⟶ (y ⊗ x) ⊗ (b ⊗ a)` of a braided monoidal category is read
as the naturality of the multiplication `(a, b) ↦ b ⊗ a` in the functors `x ⊗ -` and `y ⊗ -`.
The lemmas here are what this naturality needs: compatibility with a further object `c` acting
from the right on either variable, with two such functors one after the other, with morphisms
and with the unit.

## Main results

* `HigherFusion.Suspension.interchange_left`, `HigherFusion.Suspension.interchange_right`.
* `HigherFusion.Suspension.interchange_comp`, `HigherFusion.Suspension.interchange_natural`,
  `HigherFusion.Suspension.interchange_one`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace HigherFusion.Suspension

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- The interchange commutes with an object acting on the right of the second pair. -/
theorem interchange_left (y b x a c : D) :
    tensorμ y b x (a ⊗ c) ≫ (y ⊗ x) ◁ (α_ b a c).inv ≫ (α_ (y ⊗ x) (b ⊗ a) c).inv =
      (y ⊗ b) ◁ (α_ x a c).inv ≫ (α_ (y ⊗ b) (x ⊗ a) c).inv ≫ tensorμ y b x a ▷ c := by
  simp only [tensorμ]
  monoidal

/-- The interchange commutes with an object acting on the right of the first pair, past the
second pair by the braiding. -/
theorem interchange_right (y b x a c : D) :
    tensorμ y (b ⊗ c) x a ≫
        (y ⊗ x) ◁ ((α_ b c a).hom ≫ b ◁ (β_ c a).hom ≫ (α_ b a c).inv) ≫
          (α_ (y ⊗ x) (b ⊗ a) c).inv =
      (α_ y b c).inv ▷ (x ⊗ a) ≫ ((α_ (y ⊗ b) c (x ⊗ a)).hom ≫
        (y ⊗ b) ◁ (β_ c (x ⊗ a)).hom ≫ (α_ (y ⊗ b) (x ⊗ a) c).inv) ≫ tensorμ y b x a ▷ c := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ y ◁ b ◁ ((β_ c x).hom ▷ a) ⊗≫
        y ◁ (((β_ b x).hom ▷ (c ⊗ a)) ≫ (x ⊗ b) ◁ (β_ c a).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ y ◁ b ◁ ((β_ c x).hom ▷ a) ⊗≫
        y ◁ ((b ⊗ x) ◁ (β_ c a).hom ≫ (β_ b x).hom ▷ (a ⊗ c)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by monoidal

/-- Two interchanges one after the other are one interchange, up to the interchange of the
acting objects. -/
theorem interchange_comp (y y' x x' b a : D) :
    tensorμ y' (y ⊗ b) x' (x ⊗ a) ≫ (y' ⊗ x') ◁ tensorμ y b x a ≫
        (α_ (y' ⊗ x') (y ⊗ x) (b ⊗ a)).inv =
      ((α_ y' y b).inv ⊗ₘ (α_ x' x a).inv) ≫ tensorμ (y' ⊗ y) b (x' ⊗ x) a ≫
        tensorμ y' y x' x ▷ (b ⊗ a) := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ y' ◁ y ◁ ((β_ b x').hom ▷ (x ⊗ a)) ⊗≫
        y' ◁ (((β_ y x').hom ▷ ((b ⊗ x) ⊗ a)) ≫ (x' ⊗ y) ◁ ((β_ b x).hom ▷ a))
          ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ y' ◁ y ◁ ((β_ b x').hom ▷ (x ⊗ a)) ⊗≫
        y' ◁ ((y ⊗ x') ◁ ((β_ b x).hom ▷ a) ≫ (β_ y x').hom ▷ ((x ⊗ b) ⊗ a))
          ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by monoidal

/-- The interchange is natural in the acting objects. -/
theorem interchange_natural {x x' y y' : D} (f : x ⟶ x') (g : y ⟶ y') (b a : D) :
    (g ▷ b ⊗ₘ f ▷ a) ≫ tensorμ y' b x' a = tensorμ y b x a ≫ (g ⊗ₘ f) ▷ (b ⊗ a) := by
  have h := tensorμ_natural g (𝟙 b) f (𝟙 a)
  simpa using h

/-- The interchange of unit objects is a coherence isomorphism. -/
theorem interchange_one (b a : D) :
    tensorμ (𝟙_ D) b (𝟙_ D) a ≫ (λ_ (𝟙_ D)).hom ▷ (b ⊗ a) ≫ (λ_ (b ⊗ a)).hom =
      (λ_ b).hom ⊗ₘ (λ_ a).hom := by
  simp only [tensorμ, braiding_tensorUnit_right]
  monoidal

end HigherFusion.Suspension
