/-
The open morphisms of a four-simplex whose doubled vertex is the second one of its tetrahedron.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.Pivotal.Trace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The loop of the middle edge at the second position

When the second vertex of a tetrahedron is lifted, the strand of the triangle over the edge
between the second and the third vertex passes over everything in the network. Closed on the
right, it becomes a strand that leaves the junction of the first leg below, turns round the corner
between the legs, goes over the old coupon and comes down to the junction of the second leg above,
as the loop of that edge does on the two hexagons of the dual cellulation.

## Main results

* `LatticeConjectures.rightPartialTrace_overStrand`: a strand over everything, closed on the
  right, leaves and comes back in the middle.
* `LatticeConjectures.LocalModel.rightPartialTrace_lift₁`: the lifted second vertex is the local
  model of its two vertices.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace LatticeConjectures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A strand over a coupon passes from between its inputs to the right of its outputs. -/
theorem overStrand_coupon (R : C) {A Y Q Y' : C} (u : A ⊗ Y ⟶ Q ⊗ Y') :
    𝟙 (A ⊗ R ⊗ Y) ⊗≫ A ◁ (β_ R Y).hom ⊗≫ u ▷ R =
      𝟙 _ ⊗≫ (β_ R A).inv ▷ Y ⊗≫ R ◁ u ⊗≫ (β_ R Q).hom ▷ Y' ⊗≫ Q ◁ (β_ R Y').hom ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ ((β_ R A).inv ≫ (β_ R A).hom) ▷ Y ⊗≫ A ◁ (β_ R Y).hom ⊗≫ u ▷ R := by
      rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ R A).inv ▷ Y ⊗≫ ((β_ R (A ⊗ Y)).hom ≫ u ▷ R) := by
      rw [braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ R A).inv ▷ Y ⊗≫ (R ◁ u ≫ (β_ R (Q ⊗ Y')).hom) := by
      rw [braiding_naturality_right]
    _ = _ := by rw [braiding_tensor_right_hom]; monoidal

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- A strand that comes from the right over `Y` and goes back to the right over `Z`, closed on
the right, is closed in the middle, with its dual passing over `Y` and `Z`. -/
theorem rightPartialTrace_overStrand {A B Y Z : C} (h : (A ⊗ X) ⊗ Y ⟶ (B ⊗ X) ⊗ Z) :
    Pivotal.rightPartialTrace X X' ((α_ A Y X).hom ≫ A ◁ (β_ X Y).inv ≫ (α_ A X Y).inv ≫
        h ≫ (α_ B X Z).hom ≫ B ◁ (β_ X Z).hom ≫ (α_ B Z X).inv) =
      𝟙 _ ⊗≫ A ◁ η_ X X' ▷ Y ⊗≫ (A ⊗ X) ◁ (β_ X' Y).hom ⊗≫ h ▷ X' ⊗≫
        (B ⊗ X) ◁ (β_ X' Z).inv ⊗≫ B ◁ ε_ X' X ▷ Z ⊗≫ 𝟙 _ := by
  have hη : 𝟙 (Y ⊗ 𝟙_ C) ⊗≫ Y ◁ η_ X X' ⊗≫ (β_ X Y).inv ▷ X' ⊗≫ X ◁ (β_ X' Y).inv =
      𝟙 (Y ⊗ 𝟙_ C) ⊗≫ η_ X X' ▷ Y ⊗≫ 𝟙 (X ⊗ X' ⊗ Y) := by
    calc
      _ = 𝟙 _ ⊗≫ (Y ◁ η_ X X' ≫ (β_ (X ⊗ X') Y).inv) ⊗≫ 𝟙 _ := by
        rw [braiding_tensor_left_inv]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ (𝟙_ C) Y).inv ≫ η_ X X' ▷ Y) ⊗≫ 𝟙 _ := by
        rw [braiding_inv_naturality_right]
      _ = _ := by rw [braiding_inv_tensorUnit_left]; monoidal
  have hε : 𝟙 ((X ⊗ Z) ⊗ X') ⊗≫ (β_ X Z).hom ▷ X' ⊗≫ Z ◁ ε_ X' X ⊗≫ 𝟙 Z =
      𝟙 ((X ⊗ Z) ⊗ X') ⊗≫ X ◁ (β_ X' Z).inv ⊗≫ ε_ X' X ▷ Z ⊗≫ 𝟙 Z := by
    calc
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ X' Z).inv ≫ (β_ X' Z).hom) ⊗≫ (β_ X Z).hom ▷ X' ⊗≫
            Z ◁ ε_ X' X ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (β_ X' Z).inv ⊗≫ ((β_ (X ⊗ X') Z).hom ≫ Z ◁ ε_ X' X) ⊗≫ 𝟙 _ := by
        rw [braiding_tensor_left_hom]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (β_ X' Z).inv ⊗≫ (ε_ X' X ▷ Z ≫ (β_ (𝟙_ C) Z).hom) ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_left]
      _ = _ := by rw [braiding_tensorUnit_left]; monoidal
  dsimp only [Pivotal.rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (𝟙 (Y ⊗ 𝟙_ C) ⊗≫ Y ◁ η_ X X' ⊗≫ (β_ X Y).inv ▷ X' ⊗≫
            X ◁ ((β_ X' Y).inv ≫ (β_ X' Y).hom)) ⊗≫ h ▷ X' ⊗≫
          B ◁ (𝟙 ((X ⊗ Z) ⊗ X') ⊗≫ (β_ X Z).hom ▷ X' ⊗≫ Z ◁ ε_ X' X ⊗≫ 𝟙 Z) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (𝟙 (Y ⊗ 𝟙_ C) ⊗≫ Y ◁ η_ X X' ⊗≫ (β_ X Y).inv ▷ X' ⊗≫
            X ◁ (β_ X' Y).inv) ⊗≫ (A ⊗ X) ◁ (β_ X' Y).hom ⊗≫ h ▷ X' ⊗≫
          B ◁ (𝟙 ((X ⊗ Z) ⊗ X') ⊗≫ (β_ X Z).hom ▷ X' ⊗≫ Z ◁ ε_ X' X ⊗≫ 𝟙 Z) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [hη, hε]; monoidal

variable {S T A A' P Q Y Y' Z : C}

/-- **The open morphism of the second position of a positive tetrahedron.** Below, the coupon
`g₄` of the first leg sends out the loop `X` on its right; it goes over the old coupon `u₁` and
the strand `T`, and comes down on the left of the coupon `g₀` of the second leg above. -/
theorem rightPartialTrace_position_one (g₄ : A ⊗ X ⟶ S ⊗ A') (u₁ : A' ⊗ Y ⟶ Q ⊗ Y')
    (u₃ : S ⊗ Q ⟶ P ⊗ T) (g₀ : T ⊗ Y' ⟶ X ⊗ Z) :
    Pivotal.rightPartialTrace X X' ((α_ A Y X).hom ≫ A ◁ (β_ X Y).inv ≫
        (α_ A X Y).inv ≫ g₄ ▷ Y ≫ (α_ S A' Y).hom ≫ S ◁ u₁ ≫ (α_ S Q Y').inv ≫ u₃ ▷ Y' ≫
        (α_ P T Y').hom ≫ P ◁ g₀ ≫ P ◁ (β_ X Z).hom ≫ (α_ P Z X).inv) =
      𝟙 _ ⊗≫ A ◁ η_ X X' ▷ Y ⊗≫ g₄ ▷ (X' ⊗ Y) ⊗≫ S ◁ (β_ X' A').inv ▷ Y ⊗≫
        (S ⊗ X') ◁ u₁ ⊗≫ S ◁ (β_ X' Q).hom ▷ Y' ⊗≫ u₃ ▷ (X' ⊗ Y') ⊗≫
        P ◁ (β_ X' T).inv ▷ Y' ⊗≫ (P ⊗ X') ◁ g₀ ⊗≫
        P ◁ ((β_ X' X).hom ≫ ε_ X' X) ▷ Z ⊗≫ 𝟙 _ := by
  have h := rightPartialTrace_overStrand X X'
    (g₄ ▷ Y ≫ (α_ S A' Y).hom ≫ S ◁ u₁ ≫ (α_ S Q Y').inv ≫ u₃ ▷ Y' ≫ (α_ P T Y').hom ≫
      P ◁ g₀ ≫ (α_ P X Z).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [h]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ η_ X X' ▷ Y ⊗≫ ((A ⊗ X) ◁ (β_ X' Y).hom ≫ g₄ ▷ (Y ⊗ X')) ⊗≫
          S ◁ u₁ ▷ X' ⊗≫ u₃ ▷ Y' ▷ X' ⊗≫ P ◁ g₀ ▷ X' ⊗≫
          (P ⊗ X) ◁ (β_ X' Z).inv ⊗≫ P ◁ ε_ X' X ▷ Z ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ X X' ▷ Y ⊗≫ g₄ ▷ (X' ⊗ Y) ⊗≫
          S ◁ (𝟙 (A' ⊗ X' ⊗ Y) ⊗≫ A' ◁ (β_ X' Y).hom ⊗≫ u₁ ▷ X') ⊗≫ u₃ ▷ Y' ▷ X' ⊗≫
          P ◁ g₀ ▷ X' ⊗≫ (P ⊗ X) ◁ (β_ X' Z).inv ⊗≫ P ◁ ε_ X' X ▷ Z ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ X X' ▷ Y ⊗≫ g₄ ▷ (X' ⊗ Y) ⊗≫ S ◁ (β_ X' A').inv ▷ Y ⊗≫
          (S ⊗ X') ◁ u₁ ⊗≫ S ◁ (β_ X' Q).hom ▷ Y' ⊗≫
          ((S ⊗ Q) ◁ (β_ X' Y').hom ≫ u₃ ▷ (Y' ⊗ X')) ⊗≫ P ◁ g₀ ▷ X' ⊗≫
          (P ⊗ X) ◁ (β_ X' Z).inv ⊗≫ P ◁ ε_ X' X ▷ Z ⊗≫ 𝟙 _ := by
      rw [overStrand_coupon]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ X X' ▷ Y ⊗≫ g₄ ▷ (X' ⊗ Y) ⊗≫ S ◁ (β_ X' A').inv ▷ Y ⊗≫
          (S ⊗ X') ◁ u₁ ⊗≫ S ◁ (β_ X' Q).hom ▷ Y' ⊗≫ u₃ ▷ (X' ⊗ Y') ⊗≫
          P ◁ (𝟙 (T ⊗ X' ⊗ Y') ⊗≫ T ◁ (β_ X' Y').hom ⊗≫ g₀ ▷ X') ⊗≫
          (P ⊗ X) ◁ (β_ X' Z).inv ⊗≫ P ◁ ε_ X' X ▷ Z ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ X X' ▷ Y ⊗≫ g₄ ▷ (X' ⊗ Y) ⊗≫ S ◁ (β_ X' A').inv ▷ Y ⊗≫
          (S ⊗ X') ◁ u₁ ⊗≫ S ◁ (β_ X' Q).hom ▷ Y' ⊗≫ u₃ ▷ (X' ⊗ Y') ⊗≫
          P ◁ (β_ X' T).inv ▷ Y' ⊗≫ (P ⊗ X') ◁ g₀ ⊗≫ P ◁ (β_ X' X).hom ▷ Z ⊗≫
          (P ⊗ X) ◁ ((β_ X' Z).hom ≫ (β_ X' Z).inv) ⊗≫ P ◁ ε_ X' X ▷ Z ⊗≫ 𝟙 _ := by
      rw [overStrand_coupon]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

namespace LocalModel

variable {X₀ X₂ X₂' X₃ X₃' a₀ a₀' a₁ a₂ a₂' a₃ a₃' : C}

/-- A junction bent in the middle of its triangle, with the bent strand created beside it, is the
junction with that strand passed under the triangle. -/
theorem coevaluation_comp_bendMiddleBack {P Q Q' a a' : C} [ExactPairing Q' Q]
    (f : a' ⟶ (P ⊗ Q) ⊗ a) :
    𝟙 (a' ⊗ 𝟙_ C) ⊗≫ a' ◁ η_ Q' Q ⊗≫ bendMiddleBack (Q' := Q') f ▷ Q =
      𝟙 _ ⊗≫ f ⊗≫ P ◁ (β_ a Q).inv ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (a' ◁ η_ Q' Q ≫ f ▷ (Q' ⊗ Q)) ⊗≫
          (P ◁ (β_ a Q).inv) ▷ (Q' ⊗ Q) ⊗≫ (P ⊗ a) ◁ ε_ Q' Q ▷ Q ⊗≫ 𝟙 _ := by
      dsimp only [bendMiddleBack]; monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ ((P ⊗ Q) ⊗ a) ◁ η_ Q' Q ⊗≫ P ◁ (β_ a Q).inv ▷ (Q' ⊗ Q) ⊗≫
          (P ⊗ a) ◁ ε_ Q' Q ▷ Q ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ P ◁ ((Q ⊗ a) ◁ η_ Q' Q ≫ (β_ a Q).inv ▷ (Q' ⊗ Q)) ⊗≫
          (P ⊗ a) ◁ ε_ Q' Q ▷ Q ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ P ◁ (β_ a Q).inv ⊗≫
          (P ⊗ a) ◁ (Q ◁ η_ Q' Q ⊗≫ ε_ Q' Q ▷ Q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- A cup created to the right of an edge, its first strand passed under the edge, is the cup
created to the left with its second strand under. -/
theorem coevaluation_under_edge (a Y Y' : C) [ExactPairing Y Y'] :
    𝟙 (a ⊗ 𝟙_ C) ⊗≫ a ◁ η_ Y Y' ⊗≫ (β_ a Y).hom ▷ Y' =
      𝟙 _ ⊗≫ η_ Y Y' ▷ a ⊗≫ Y ◁ (β_ a Y').inv ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ a ◁ η_ Y Y' ⊗≫ (β_ a Y).hom ▷ Y' ⊗≫
          Y ◁ ((β_ a Y').hom ≫ (β_ a Y').inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (a ◁ η_ Y Y' ≫ (β_ a (Y ⊗ Y')).hom) ⊗≫ Y ◁ (β_ a Y').inv ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_right_hom]; monoidal
    _ = _ := by rw [braiding_naturality_right, braiding_tensorUnit_right]; monoidal

/-- **The lift of the second vertex.** Closed on its open strand, it is the local model: the
strand of the middle edge turns round the corner between the legs below, carries the inverse twist
`t` on the inner edge and goes over the first leg above. -/
theorem rightPartialTrace_lift₁ [ExactPairing X₂ X₂'] [ExactPairing X₂' X₂]
    [ExactPairing X₃' X₃] (t : X₂' ≅ X₂')
    (hε : (β_ X₂' X₂).hom ≫ ε_ X₂' X₂ = t.inv ▷ X₂ ≫ ε_ X₂ X₂')
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (X₀ ⊗ X₂') ⊗ a₃)
    (g₂ : (X₀ ⊗ X₃') ⊗ a₂ ⟶ a₂') (g₀ : (X₂' ⊗ X₃) ⊗ a₀ ⟶ a₀') :
    Pivotal.rightPartialTrace X₂ X₂' (lift₁ u f₃ g₂ g₀) =
      (f₃ ⊗ₘ (λ_ a₁).inv) ≫ fuseCornerOne X₀ X₂' a₃ a₁ ≫ (X₀ ⊗ X₂') ◁ u ≫
        (X₀ ◁ t.inv) ▷ (a₂ ⊗ a₀) ≫ cornerPair X₀ X₂' a₂ a₀ ≫ (g₂ ⊗ₘ g₀) := by
  have hcap : 𝟙 (X₂' ⊗ 𝟙_ C) ⊗≫ X₂' ◁ η_ X₂ X₂' ⊗≫
      ((β_ X₂' X₂).hom ≫ ε_ X₂' X₂) ▷ X₂' ⊗≫ 𝟙 X₂' = 𝟙 _ ⊗≫ t.inv ⊗≫ 𝟙 _ := by
    rw [hε]
    calc
      _ = 𝟙 _ ⊗≫ (X₂' ◁ η_ X₂ X₂' ≫ t.inv ▷ (X₂ ⊗ X₂')) ⊗≫ ε_ X₂ X₂' ▷ X₂' ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ t.inv ⊗≫ (X₂' ◁ η_ X₂ X₂' ⊗≫ ε_ X₂ X₂' ▷ X₂') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [lift₁, rightPartialTrace_position_one]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (a₃' ⊗ 𝟙_ C) ⊗≫ a₃' ◁ η_ X₂ X₂' ⊗≫ bendMiddleBack (Q' := X₂) f₃ ▷ X₂') ▷ a₁ ⊗≫
          X₀ ◁ (β_ X₂' a₃).inv ▷ a₁ ⊗≫ (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ (β_ X₂' a₂).hom ▷ a₀ ⊗≫
          X₀ ◁ (𝟙 (a₂ ⊗ 𝟙_ C) ⊗≫ a₂ ◁ η_ X₃' X₃ ⊗≫ (β_ a₂ X₃').hom ▷ X₃) ▷ (X₂' ⊗ a₀) ⊗≫
          g₂ ▷ X₃ ▷ (X₂' ⊗ a₀) ⊗≫ a₂' ◁ (β_ X₂' X₃).inv ▷ a₀ ⊗≫
          a₂' ◁ (X₂' ◁ η_ X₂ X₂' ▷ (X₃ ⊗ a₀)) ⊗≫
          a₂' ◁ ((X₂' ⊗ X₂) ◁ g₀ ≫ ((β_ X₂' X₂).hom ≫ ε_ X₂' X₂) ▷ a₀') ⊗≫ 𝟙 _ := by
      dsimp only [bendMiddle, bendFirstBack]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 (a₃' ⊗ 𝟙_ C) ⊗≫ f₃ ⊗≫ X₀ ◁ (β_ a₃ X₂').inv ⊗≫
            𝟙 ((X₀ ⊗ a₃) ⊗ X₂')) ▷ a₁ ⊗≫
          X₀ ◁ (β_ X₂' a₃).inv ▷ a₁ ⊗≫ (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ (β_ X₂' a₂).hom ▷ a₀ ⊗≫
          X₀ ◁ (η_ X₃' X₃ ▷ a₂ ⊗≫ X₃' ◁ (β_ a₂ X₃).inv) ▷ (X₂' ⊗ a₀) ⊗≫
          g₂ ▷ X₃ ▷ (X₂' ⊗ a₀) ⊗≫ a₂' ◁ (β_ X₂' X₃).inv ▷ a₀ ⊗≫
          a₂' ◁ (𝟙 (X₂' ⊗ 𝟙_ C) ⊗≫ X₂' ◁ η_ X₂ X₂' ⊗≫
            ((β_ X₂' X₂).hom ≫ ε_ X₂' X₂) ▷ X₂' ⊗≫ 𝟙 X₂') ▷ (X₃ ⊗ a₀) ⊗≫
          a₂' ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_bendMiddleBack, coevaluation_under_edge, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁ ⊗≫ X₀ ◁ ((β_ a₃ X₂').inv ≫ (β_ X₂' a₃).inv) ▷ a₁ ⊗≫
          (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ (β_ X₂' a₂).hom ▷ a₀ ⊗≫
          X₀ ◁ η_ X₃' X₃ ▷ (a₂ ⊗ X₂' ⊗ a₀) ⊗≫
          (X₀ ⊗ X₃') ◁ (β_ a₂ X₃).inv ▷ (X₂' ⊗ a₀) ⊗≫
          g₂ ▷ (X₃ ⊗ X₂' ⊗ a₀) ⊗≫
          a₂' ◁ ((β_ X₂' X₃).inv ≫ t.inv ▷ X₃) ▷ a₀ ⊗≫
          a₂' ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [hcap]; monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁ ⊗≫ X₀ ◁ ((β_ a₃ X₂').inv ≫ (β_ X₂' a₃).inv) ▷ a₁ ⊗≫
          (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ (β_ X₂' a₂).hom ▷ a₀ ⊗≫
          X₀ ◁ η_ X₃' X₃ ▷ (a₂ ⊗ X₂' ⊗ a₀) ⊗≫
          (X₀ ⊗ X₃') ◁ (β_ a₂ X₃).inv ▷ (X₂' ⊗ a₀) ⊗≫
          (g₂ ▷ (X₃ ⊗ X₂' ⊗ a₀) ≫ a₂' ◁ (X₃ ◁ t.inv ▷ a₀)) ⊗≫
          a₂' ◁ (β_ X₂' X₃).inv ▷ a₀ ⊗≫ a₂' ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [← braiding_inv_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁ ⊗≫ X₀ ◁ ((β_ a₃ X₂').inv ≫ (β_ X₂' a₃).inv) ▷ a₁ ⊗≫
          (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ (β_ X₂' a₂).hom ▷ a₀ ⊗≫
          X₀ ◁ η_ X₃' X₃ ▷ (a₂ ⊗ X₂' ⊗ a₀) ⊗≫
          X₀ ◁ ((X₃' ◁ (β_ a₂ X₃).inv) ▷ X₂' ⊗≫ ((X₃' ⊗ a₂) ⊗ X₃) ◁ t.inv) ▷ a₀ ⊗≫
          (g₂ ▷ X₃ ▷ (X₂' ⊗ a₀)) ⊗≫
          a₂' ◁ (β_ X₂' X₃).inv ▷ a₀ ⊗≫ a₂' ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁ ⊗≫ X₀ ◁ ((β_ a₃ X₂').inv ≫ (β_ X₂' a₃).inv) ▷ a₁ ⊗≫
          (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ (β_ X₂' a₂).hom ▷ a₀ ⊗≫
          X₀ ◁ (η_ X₃' X₃ ▷ (a₂ ⊗ X₂') ≫ (X₃' ⊗ X₃) ◁ (a₂ ◁ t.inv)) ▷ a₀ ⊗≫
          X₀ ◁ X₃' ◁ (β_ a₂ X₃).inv ▷ (X₂' ⊗ a₀) ⊗≫
          ((g₂ ▷ (X₃ ⊗ X₂')) ≫ a₂' ◁ (β_ X₂' X₃).inv) ▷ a₀ ⊗≫ a₂' ◁ g₀ ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ f₃ ▷ a₁ ⊗≫ X₀ ◁ ((β_ a₃ X₂').inv ≫ (β_ X₂' a₃).inv) ▷ a₁ ⊗≫
              (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ (β_ X₂' a₂).hom ▷ a₀ ⊗≫
              X₀ ◁ η_ X₃' X₃ ▷ (a₂ ⊗ X₂' ⊗ a₀) ⊗≫
              X₀ ◁ X₃' ◁ ((β_ a₂ X₃).inv ▷ X₂' ≫ (a₂ ⊗ X₃) ◁ t.inv) ▷ a₀ ⊗≫
              ((g₂ ▷ (X₃ ⊗ X₂')) ≫ a₂' ◁ (β_ X₂' X₃).inv) ▷ a₀ ⊗≫ a₂' ◁ g₀ ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁ ⊗≫ X₀ ◁ ((β_ a₃ X₂').inv ≫ (β_ X₂' a₃).inv) ▷ a₁ ⊗≫
          (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ ((β_ X₂' a₂).hom ≫ a₂ ◁ t.inv) ▷ a₀ ⊗≫
          X₀ ◁ η_ X₃' X₃ ▷ (a₂ ⊗ X₂' ⊗ a₀) ⊗≫
          (X₀ ⊗ X₃') ◁ (β_ a₂ X₃).inv ▷ (X₂' ⊗ a₀) ⊗≫
          ((g₂ ▷ (X₃ ⊗ X₂')) ≫ a₂' ◁ (β_ X₂' X₃).inv) ▷ a₀ ⊗≫ a₂' ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁ ⊗≫ X₀ ◁ ((β_ a₃ X₂').inv ≫ (β_ X₂' a₃).inv) ▷ a₁ ⊗≫
          (X₀ ⊗ X₂') ◁ u ⊗≫ X₀ ◁ (t.inv ▷ a₂ ≫ (β_ X₂' a₂).hom) ▷ a₀ ⊗≫
          X₀ ◁ η_ X₃' X₃ ▷ (a₂ ⊗ X₂' ⊗ a₀) ⊗≫
          (X₀ ⊗ X₃') ◁ (β_ a₂ X₃).inv ▷ (X₂' ⊗ a₀) ⊗≫
          ((X₀ ⊗ X₃') ⊗ a₂) ◁ (β_ X₂' X₃).inv ▷ a₀ ⊗≫
          (g₂ ▷ ((X₂' ⊗ X₃) ⊗ a₀) ≫ a₂' ◁ g₀) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left, ← whisker_exchange]; monoidal
    _ = _ := by
      rw [← tensorHom_def]
      dsimp only [fuseCornerOne, cornerPair]
      rw [tensorHom_def, braiding_tensor_left_inv, tensorHom_def]
      monoidal

end LocalModel

end LatticeConjectures
