/-
Position two of the local identity of the Crane–Yetter symbol.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.PositionOne
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.Pivotal.Twist
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The lift of the third vertex of a tetrahedron

Closed on the strand of the last edge, the four coupons of a lifted third vertex are the two
vertices of the coupon: the strand of the middle edge goes round the corner over the coupon at
the top, that of the last edge under it.

## Main results

* `LatticeConjectures.LocalModel.rightPartialTrace_lift₂`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace LatticeConjectures.LocalModel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A coupon below a strand is a coupon beside it. -/
theorem braiding_whiskerLeft_comp_braiding_inv (R : C) {V W b c : C} (K : V ⊗ b ⟶ W ⊗ c) :
    (β_ V R).hom ▷ b ≫ (α_ R V b).hom ≫ R ◁ K ≫ (α_ R W c).inv ≫ (β_ W R).inv ▷ c =
      (α_ V R b).hom ≫ V ◁ (β_ b R).inv ≫ (α_ V b R).inv ≫ K ▷ R ≫ (α_ W c R).hom ≫
        W ◁ (β_ c R).hom ≫ (α_ W R c).inv := by
  have h := braiding_naturality_left K R
  rw [braiding_tensor_left_hom, braiding_tensor_left_hom] at h
  simp only [Category.assoc] at h
  rw [← cancel_mono ((β_ W R).hom ▷ c ≫ (α_ R W c).hom)]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  simp

variable {P Q Q' a a' : C}

/-- A middle junction over an end. -/
theorem bendMiddle_comp_cap [ExactPairing Q Q'] (g : (P ⊗ Q) ⊗ a ⟶ a') :
    (bendMiddle g : P ⊗ a ⟶ a' ⊗ Q') ▷ Q ⊗≫ a' ◁ ε_ Q Q' ⊗≫ 𝟙 a' =
      𝟙 _ ⊗≫ P ◁ (β_ a Q).hom ⊗≫ g := by
  calc
    _ = 𝟙 _ ⊗≫ (P ⊗ a) ◁ η_ Q Q' ▷ Q ⊗≫
        (((P ◁ (β_ a Q).hom) ⊗≫ g) ▷ (Q' ⊗ Q) ≫ a' ◁ ε_ Q Q') ⊗≫ 𝟙 _ := by
      simp only [bendMiddle]; monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ a) ◁ (η_ Q Q' ▷ Q ⊗≫ Q ◁ ε_ Q Q') ⊗≫ P ◁ (β_ a Q).hom ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable {X₀ X₀' X₁ X₃ X₃' a₀ a₀' a₁ a₁' a₂ a₃ a₃' : C}

/-- **The lift of the third vertex**, closed on the strand of the last edge. -/
theorem rightPartialTrace_lift₂ [ExactPairing X₀ X₀'] [ExactPairing X₃ X₃'] [ExactPairing X₃' X₃]
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (X₀' ⊗ X₁) ⊗ a₃) (f₁ : a₁' ⟶ (X₀ ⊗ X₃') ⊗ a₁)
    (g₀ : (X₁ ⊗ X₃') ⊗ a₀ ⟶ a₀') :
    Pivotal.rightPartialTrace X₃ X₃' (lift₂ u f₃ f₁ g₀) =
      (f₃ ⊗ₘ f₁) ≫ fuseCornerCross X₁ X₃' a₃ a₁ ≫ (X₃' ⊗ X₁) ◁ u ≫
        cornerTwo X₁ X₃' a₂ a₀ ≫ ((λ_ a₂).hom ⊗ₘ g₀) := by
  have hu : (β_ X₁ a₃).inv ▷ a₁ ⊗≫ X₁ ◁ u ⊗≫ (β_ X₁ a₂).hom ▷ a₀ =
      𝟙 _ ⊗≫ a₃ ◁ (β_ X₁ a₁).hom ⊗≫ u ▷ X₁ ⊗≫ a₂ ◁ (β_ X₁ a₀).inv ⊗≫ 𝟙 _ := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 (a₃ ⊗ X₁ ⊗ a₁) ⊗≫ a₃ ◁ (β_ X₁ a₁).hom ⊗≫ u ▷ X₁) ⊗≫
          a₂ ◁ (β_ X₁ a₀).inv ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (β_ X₁ a₃).inv ▷ a₁ ⊗≫ X₁ ◁ u ⊗≫ (β_ X₁ a₂).hom ▷ a₀ ⊗≫
          a₂ ◁ ((β_ X₁ a₀).hom ≫ (β_ X₁ a₀).inv) ⊗≫ 𝟙 _ := by
        rw [overStrand_coupon X₁ u]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ a₃' ◁ (𝟙 (a₁' ⊗ 𝟙_ C) ⊗≫ a₁' ◁ η_ X₃ X₃' ⊗≫
          (bendMiddleBack f₁ : a₁' ⊗ X₃ ⟶ X₀ ⊗ a₁) ▷ X₃') ⊗≫
        (bendLast f₃ : a₃' ⊗ X₀ ⟶ a₃ ⊗ X₁) ▷ (a₁ ⊗ X₃') ⊗≫
        a₃ ◁ (β_ X₁ a₁).hom ▷ X₃' ⊗≫ u ▷ X₁ ▷ X₃' ⊗≫
        a₂ ◁ (β_ X₁ a₀).inv ▷ X₃' ⊗≫
        a₂ ◁ ((bendMiddle g₀ : X₁ ⊗ a₀ ⟶ a₀' ⊗ X₃) ▷ X₃' ⊗≫ a₀' ◁ ε_ X₃' X₃ ⊗≫ 𝟙 a₀') ⊗≫ 𝟙 _ := by
      simp only [Pivotal.rightPartialTrace, lift₂]; monoidal
    _ = 𝟙 _ ⊗≫ a₃' ◁ f₁ ⊗≫ a₃' ◁ X₀ ◁ (β_ a₁ X₃').inv ⊗≫
        (bendLast f₃ : a₃' ⊗ X₀ ⟶ a₃ ⊗ X₁) ▷ (a₁ ⊗ X₃') ⊗≫
        a₃ ◁ (β_ X₁ a₁).hom ▷ X₃' ⊗≫ u ▷ X₁ ▷ X₃' ⊗≫
        a₂ ◁ (β_ X₁ a₀).inv ▷ X₃' ⊗≫ a₂ ◁ X₁ ◁ (β_ a₀ X₃').hom ⊗≫ a₂ ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_bendMiddleBack, bendMiddle_comp_cap]; monoidal
    _ = 𝟙 _ ⊗≫ a₃' ◁ f₁ ⊗≫ (bendLast f₃ : a₃' ⊗ X₀ ⟶ a₃ ⊗ X₁) ▷ (X₃' ⊗ a₁) ⊗≫
        (a₃ ⊗ X₁) ◁ (β_ a₁ X₃').inv ⊗≫
        (𝟙 ((a₃ ⊗ X₁) ⊗ a₁) ⊗≫ a₃ ◁ (β_ X₁ a₁).hom ⊗≫ u ▷ X₁ ⊗≫ a₂ ◁ (β_ X₁ a₀).inv ⊗≫
          𝟙 ((a₂ ⊗ X₁) ⊗ a₀)) ▷ X₃' ⊗≫ (a₂ ⊗ X₁) ◁ (β_ a₀ X₃').hom ⊗≫ a₂ ◁ g₀ ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ a₃' ◁ f₁ ⊗≫
            ((a₃' ⊗ X₀) ◁ (β_ a₁ X₃').inv ≫ (bendLast f₃ : a₃' ⊗ X₀ ⟶ a₃ ⊗ X₁) ▷ (a₁ ⊗ X₃')) ⊗≫
            a₃ ◁ (β_ X₁ a₁).hom ▷ X₃' ⊗≫ u ▷ X₁ ▷ X₃' ⊗≫ a₂ ◁ (β_ X₁ a₀).inv ▷ X₃' ⊗≫
            a₂ ◁ X₁ ◁ (β_ a₀ X₃').hom ⊗≫ a₂ ◁ g₀ ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a₃' ◁ f₁ ⊗≫ f₃ ▷ (X₀ ⊗ X₃' ⊗ a₁) ⊗≫
        X₀' ◁ (β_ a₃ X₁).inv ▷ X₀ ▷ (X₃' ⊗ a₁) ⊗≫
        ((α_ X₀' (a₃ ⊗ X₁) X₀).inv ≫ (β_ (a₃ ⊗ X₁) X₀').inv ▷ X₀ ≫ (α_ _ _ _).hom ≫
          (a₃ ⊗ X₁) ◁ ε_ X₀ X₀' ≫ (ρ_ _).hom) ▷ (X₃' ⊗ a₁) ⊗≫ (a₃ ⊗ X₁) ◁ (β_ a₁ X₃').inv ⊗≫
        ((β_ X₁ a₃).inv ▷ a₁ ⊗≫ X₁ ◁ u ⊗≫ (β_ X₁ a₂).hom ▷ a₀) ▷ X₃' ⊗≫
        (a₂ ⊗ X₁) ◁ (β_ a₀ X₃').hom ⊗≫ a₂ ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [hu]; simp only [bendLast]; monoidal
    _ = 𝟙 _ ⊗≫ a₃' ◁ f₁ ⊗≫ f₃ ▷ (X₀ ⊗ X₃' ⊗ a₁) ⊗≫
        X₀' ◁ ((β_ a₃ X₁).inv ▷ X₀ ≫ (β_ (a₃ ⊗ X₁) X₀).hom) ▷ (X₃' ⊗ a₁) ⊗≫
        ε_ X₀ X₀' ▷ (a₃ ⊗ X₁) ▷ (X₃' ⊗ a₁) ⊗≫ (a₃ ⊗ X₁) ◁ (β_ a₁ X₃').inv ⊗≫
        ((β_ X₁ a₃).inv ▷ a₁ ⊗≫ X₁ ◁ u ⊗≫ (β_ X₁ a₂).hom ▷ a₀) ▷ X₃' ⊗≫
        (a₂ ⊗ X₁) ◁ (β_ a₀ X₃').hom ⊗≫ a₂ ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [← Pivotal.whiskerLeft_braiding_comp_cap]; monoidal
    _ = 𝟙 _ ⊗≫ a₃' ◁ f₁ ⊗≫ f₃ ▷ (X₀ ⊗ X₃' ⊗ a₁) ⊗≫
        X₀' ◁ (β_ (X₁ ⊗ a₃) X₀).hom ▷ (X₃' ⊗ a₁) ⊗≫
        ((X₀' ⊗ X₀) ◁ (β_ a₃ X₁).inv ≫ ε_ X₀ X₀' ▷ (a₃ ⊗ X₁)) ▷ (X₃' ⊗ a₁) ⊗≫
        (a₃ ⊗ X₁) ◁ (β_ a₁ X₃').inv ⊗≫
        ((β_ X₁ a₃).inv ▷ a₁ ⊗≫ X₁ ◁ u ⊗≫ (β_ X₁ a₂).hom ▷ a₀) ▷ X₃' ⊗≫
        (a₂ ⊗ X₁) ◁ (β_ a₀ X₃').hom ⊗≫ a₂ ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ a₃' ◁ f₁ ⊗≫ f₃ ▷ (X₀ ⊗ X₃' ⊗ a₁) ⊗≫
        X₀' ◁ (β_ (X₁ ⊗ a₃) X₀).hom ▷ (X₃' ⊗ a₁) ⊗≫ ε_ X₀ X₀' ▷ (X₁ ⊗ a₃) ▷ (X₃' ⊗ a₁) ⊗≫
        (β_ a₃ X₁).inv ▷ (X₃' ⊗ a₁) ⊗≫
        ((a₃ ⊗ X₁) ◁ (β_ a₁ X₃').inv ≫ (β_ X₁ a₃).inv ▷ (a₁ ⊗ X₃')) ⊗≫
        X₁ ◁ u ▷ X₃' ⊗≫ (β_ X₁ a₂).hom ▷ (a₀ ⊗ X₃') ⊗≫
        (a₂ ⊗ X₁) ◁ (β_ a₀ X₃').hom ⊗≫ a₂ ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a₃' ◁ f₁ ⊗≫ f₃ ▷ (X₀ ⊗ X₃' ⊗ a₁) ⊗≫
        X₀' ◁ (β_ (X₁ ⊗ a₃) X₀).hom ▷ (X₃' ⊗ a₁) ⊗≫ ε_ X₀ X₀' ▷ (X₁ ⊗ a₃) ▷ (X₃' ⊗ a₁) ⊗≫
        ((β_ a₃ X₁).inv ≫ (β_ X₁ a₃).inv) ▷ (X₃' ⊗ a₁) ⊗≫
        ((α_ (X₁ ⊗ a₃) X₃' a₁).hom ≫ (X₁ ⊗ a₃) ◁ (β_ a₁ X₃').inv ≫ (α_ _ _ _).inv ≫
          (𝟙 ((X₁ ⊗ a₃) ⊗ a₁) ⊗≫ X₁ ◁ u ⊗≫ (β_ X₁ a₂).hom ▷ a₀ ⊗≫
            𝟙 ((a₂ ⊗ X₁) ⊗ a₀)) ▷ X₃' ≫
          (α_ _ _ _).hom ≫ (a₂ ⊗ X₁) ◁ (β_ a₀ X₃').hom ≫ (α_ (a₂ ⊗ X₁) X₃' a₀).inv) ⊗≫
        a₂ ◁ g₀ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← braiding_whiskerLeft_comp_braiding_inv]
      rw [tensorHom_def' f₃, tensorHom_def]
      simp only [fuseCornerCross, cornerTwo]
      monoidal

end LatticeConjectures.LocalModel
