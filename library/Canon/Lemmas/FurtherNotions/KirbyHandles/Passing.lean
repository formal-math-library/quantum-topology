/-
Strands which pass two others in a braided monoidal category.
-/
import Canon.Lemmas.FurtherNotions.AdjoinedStates.Congruence
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Passing strands

An arc between two ends of a self-dual object can be used to pass the object over or under its
neighbours.

## Main results

* `FurtherNotions.KirbyHandles.Passing.comp_left`, `FurtherNotions.KirbyHandles.Passing.comp_right`: an arc
  on the left or on the right is straightened.
* `FurtherNotions.KirbyHandles.Passing.exchange_inv_comp`: an object in front of others and one behind
  them may pass in either order.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles.Passing

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : C) {L R : C} (S : C)
  [ExactPairing S S]

/-- An arc that has passed its neighbour on the left is straightened: the strand itself passes the
neighbour. -/
theorem comp_left (g : S ⊗ L ⟶ L ⊗ S) :
    ((((ρ_ (B ⊗ S)).inv ≫ (B ⊗ S) ◁ η_ S S) ▷ (L ⊗ R) ≫ (α_ _ _ _).hom) ≫
        (B ⊗ S) ◁ ((α_ S S (L ⊗ R)).hom ≫ S ◁ ((α_ _ _ _).inv ≫ g ▷ R))) ≫
          (α_ B S _).hom ≫ B ◁ ((α_ _ _ _).inv ≫ ε_ S S ▷ ((L ⊗ S) ⊗ R) ≫ (λ_ _).hom) =
      (α_ B S (L ⊗ R)).hom ≫ B ◁ ((α_ _ _ _).inv ≫ g ▷ R) := by
  calc _ = 𝟙 _ ⊗≫ B ◁ S ◁ η_ S S ▷ (L ⊗ R) ⊗≫ B ◁ ((S ⊗ S) ◁ g ≫ ε_ S S ▷ (L ⊗ S)) ▷ R ⊗≫
        𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (S ◁ η_ S S ⊗≫ ε_ S S ▷ S) ▷ L ▷ R ⊗≫ B ◁ g ▷ R ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal

/-- A crossing read from the other side. -/
def turned (g : R ⊗ S ⟶ S ⊗ R) : S ⊗ R ⟶ R ⊗ S :=
  𝟙 _ ⊗≫ S ◁ R ◁ η_ S S ⊗≫ S ◁ g ▷ S ⊗≫ ε_ S S ▷ (R ⊗ S) ⊗≫ 𝟙 _

/-- An arc that has passed its neighbour on the right is straightened: the strand passes the
neighbour by the crossing read from the other side. -/
theorem comp_right (k : S ⊗ L ⟶ L ⊗ S) (g : R ⊗ S ⟶ S ⊗ R) :
    (B ⊗ S) ◁ (((ρ_ (L ⊗ R)).inv ≫ (L ⊗ R) ◁ η_ S S) ≫ (α_ _ _ _).hom ≫
        L ◁ ((α_ _ _ _).inv ≫ g ▷ S)) ≫ (α_ B S _).hom ≫ B ◁ ((α_ _ _ _).inv ≫
          k ▷ ((S ⊗ R) ⊗ S) ≫ (α_ _ _ _).hom ≫ L ◁ (S ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
            ε_ S S ▷ (R ⊗ S) ≫ (λ_ _).hom)) =
      (α_ B S (L ⊗ R)).hom ≫ B ◁ ((α_ _ _ _).inv ≫ k ▷ R ≫ (α_ _ _ _).hom ≫ L ◁ turned S g) := by
  calc _ = 𝟙 _ ⊗≫ B ◁ ((S ⊗ L) ◁ (𝟙 R ⊗≫ R ◁ η_ S S ⊗≫ g ▷ S) ≫ k ▷ ((S ⊗ R) ⊗ S)) ⊗≫
        B ◁ L ◁ ε_ S S ▷ (R ⊗ S) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [whisker_exchange, turned]
        monoidal

variable [BraidedCategory C]

/-- The braiding read from the other side is the inverse braiding. -/
theorem turned_braiding : turned S (β_ R S).hom = (β_ R S).inv := by
  rw [← cancel_epi (β_ R S).hom, Iso.hom_inv_id]
  calc _ = 𝟙 _ ⊗≫ ((β_ R S).hom ▷ 𝟙_ C ≫ (S ⊗ R) ◁ η_ S S) ⊗≫ S ◁ (β_ R S).hom ▷ S ⊗≫
        ε_ S S ▷ (R ⊗ S) ⊗≫ 𝟙 _ := by
        rw [turned]
        monoidal
    _ = 𝟙 _ ⊗≫ R ◁ S ◁ η_ S S ⊗≫ ((β_ R (S ⊗ S)).hom ≫ ε_ S S ▷ R) ▷ S ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ R ◁ (S ◁ η_ S S ⊗≫ ε_ S S ▷ S) ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal

/-- The inverse braiding read from the other side is the braiding. -/
theorem turned_braiding_inv : turned S (β_ S R).inv = (β_ S R).hom :=
  @turned_braiding _ _ _ R S _ (reverseBraiding C)

omit [ExactPairing S S]

open AdjoinedStates

/-- Two objects change places with a third one by turns. -/
theorem exchange_tensor_left (Z W Q : C) : (exchange B (Z ⊗ W) Q).hom =
    (α_ B Z W).inv ▷ Q ≫ (exchange (B ⊗ Z) W Q).hom ≫ (exchange B Z Q).hom ▷ W ≫
      (α_ (B ⊗ Q) Z W).hom := by
  simp only [exchange_hom, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- Two objects change places with a third one by turns, also for the inverse exchange. -/
theorem exchange_tensor_right_inv (Z W Q : C) : (exchange B Q (Z ⊗ W)).inv =
    (α_ B Z W).inv ▷ Q ≫ (exchange (B ⊗ Z) Q W).inv ≫ (exchange B Q Z).inv ▷ W ≫
      (α_ (B ⊗ Q) Z W).hom := by
  simp only [exchange_inv, BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- An object that passes in front of `Q` may pass the one behind `Q` first. -/
theorem exchange_inv_comp {Z W Q : C} (g : Z ⊗ Q ⟶ Q ⊗ Z) :
    (exchange (B ⊗ Z) Q W).inv ≫ ((α_ B Z Q).hom ≫ B ◁ g ≫ (α_ B Q Z).inv) ▷ W =
      (exchange B Z W).hom ▷ Q ≫ ((α_ (B ⊗ W) Z Q).hom ≫ (B ⊗ W) ◁ g ≫ (α_ (B ⊗ W) Q Z).inv) ≫
        (α_ (B ⊗ W) Q Z).hom ≫ (exchange B (Q ⊗ Z) W).inv ≫ (α_ B Q Z).inv ▷ W := by
  symm
  calc _ = 𝟙 _ ⊗≫ B ◁ (β_ Z W).hom ▷ Q ⊗≫ B ◁ (W ◁ g ≫ (β_ (Q ⊗ Z) W).inv) ⊗≫ 𝟙 _ := by
        rw [exchange_hom, exchange_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ B ◁ ((β_ Z W).hom ≫ (β_ Z W).inv) ▷ Q ⊗≫ B ◁ Z ◁ (β_ Q W).inv ⊗≫
        B ◁ g ▷ W ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_inv_naturality_right, BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id, exchange_inv]
        monoidal

end FurtherNotions.KirbyHandles.Passing
