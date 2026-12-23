/-
Strands beside three lines that meet in the pattern `{1, 4}`.
-/
import Canon.TensorCat.FRS.InductionBimodule
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Strands beside three lines in the pattern `{1, 4}`

A line `T` with a strand `X` on its left is one line `X ⊗ T`.  Two such lines meet in a *dressed*
coupon: the second strand crosses the first line, the strands meet in a coupon `g` on the left of
the lines, the lines meet in a coupon `v`, and the second strand crosses back.  When the strands
slide over the coupons of the lines, each of the two sides of the pattern `{1, 4}` is a coupon of
the three strands beside one of the three lines.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.dressed`: dressed coupons.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.dressed_three`, `dressed_two`: the two sides.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B E F G Q S T V W Z : C}

/-- **A dressed coupon**: the coupon `g` of two strands beside the coupon `v` of the two lines on
whose left they run; the second strand crosses the first line by `b` before and by `s` after. -/
def dressed {P P' Q' : C} (b : T ⊗ Q ⟶ Q ⊗ T) (g : P ⊗ Q ⟶ P' ⊗ Q') (v : T ⊗ T ⟶ T ⊗ T)
    (s : Q' ⊗ T ⟶ T ⊗ Q') : (P ⊗ T) ⊗ (Q ⊗ T) ⟶ (P' ⊗ T) ⊗ (Q' ⊗ T) :=
  𝟙 _ ⊗≫ P ◁ b ▷ T ⊗≫ (g ⊗ₘ v) ⊗≫ P' ◁ s ▷ T ⊗≫ 𝟙 _

set_option maxHeartbeats 1000000 in
/-- **Three dressed coupons** are a coupon of three strands beside a coupon of three lines, when the
strands slide over the coupons of the lines. -/
theorem dressed_three {f : T ⊗ F ⟶ F ⊗ T} {q₀ q₁ : T ⊗ Q ⟶ Q ⊗ T} {s : S ⊗ T ⟶ T ⊗ S}
    {w : T ⊗ W ⟶ W ⊗ T} {v v' : V ⊗ T ⟶ T ⊗ V} {z : Z ⊗ T ⟶ T ⊗ Z} {t₀ t₁ : T ⊗ T ⟶ T ⊗ T}
    {g₁ : A ⊗ F ⟶ G ⊗ S} {g₂ : S ⊗ Q ⟶ W ⊗ V} {g₃ : G ⊗ W ⟶ E ⊗ Z}
    (hstar : s ▷ Q ⊗≫ T ◁ g₂ ⊗≫ w ▷ V = 𝟙 _ ⊗≫ S ◁ q₀ ⊗≫ g₂ ▷ T ⊗≫ W ◁ v ⊗≫ 𝟙 _)
    (h₁ : t₁ ▷ Q ⊗≫ T ◁ q₁ ⊗≫ q₀ ▷ T ⊗≫ 𝟙 (Q ⊗ (T ⊗ T)) = 𝟙 _ ⊗≫ T ◁ q₀ ⊗≫ q₁ ▷ T ⊗≫ Q ◁ t₁)
    (h₂ : 𝟙 (V ⊗ (T ⊗ T)) ⊗≫ v ▷ T ⊗≫ T ◁ v ⊗≫ t₀ ▷ V = V ◁ t₀ ⊗≫ v ▷ T ⊗≫ T ◁ v' ⊗≫ 𝟙 _) :
    dressed f g₁ t₁ s ▷ (Q ⊗ T) ⊗≫ (G ⊗ T) ◁ dressed q₁ g₂ t₁ v ⊗≫ dressed w g₃ t₀ z ▷ (V ⊗ T) =
      𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        ((g₁ ▷ Q ⊗≫ G ◁ g₂ ⊗≫ g₃ ▷ V) ⊗ₘ (t₁ ▷ T ⊗≫ T ◁ t₁ ⊗≫ t₀ ▷ T)) ⊗≫ (E ⊗ Z) ◁ v ▷ (T ⊗ T) ⊗≫
        (E ⊗ (Z ⊗ T)) ◁ v' ▷ T ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ 𝟙 _ := by
  simp only [dressed, tensorHom_def]
  let m₁ : V ⊗ (T ⊗ T) ⟶ T ⊗ (V ⊗ T) := V ◁ t₁ ⊗≫ v ▷ T ⊗≫ 𝟙 _
  let m₂ : (T ⊗ T) ⊗ Q ⟶ Q ⊗ (T ⊗ T) := 𝟙 _ ⊗≫ T ◁ q₀ ⊗≫ q₁ ▷ T ⊗≫ 𝟙 _
  let m₃ : V ⊗ (T ⊗ T) ⟶ (T ⊗ T) ⊗ V := 𝟙 _ ⊗≫ v ▷ T ⊗≫ T ◁ v ⊗≫ 𝟙 _
  let m₄ : V ⊗ (T ⊗ (T ⊗ T)) ⟶ V ⊗ (T ⊗ (T ⊗ T)) := V ◁ (𝟙 _ ⊗≫ t₁ ▷ T ⊗≫ T ◁ t₁ ⊗≫ 𝟙 _)
  have h₂' : m₃ ⊗≫ t₀ ▷ V = V ◁ t₀ ⊗≫ v ▷ T ⊗≫ T ◁ v' ⊗≫ 𝟙 _ :=
    Eq.trans (by simp only [m₃]; monoidal) h₂
  calc
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (Q ⊗ T))) ⊗≫ (G ⊗ S) ◁ t₁ ▷ (Q ⊗ T) ⊗≫
        G ◁ (s ▷ (T ⊗ Q) ≫ (T ⊗ S) ◁ q₁) ▷ T ⊗≫ (G ⊗ T) ◁ (g₂ ▷ (T ⊗ T)) ⊗≫ G ◁ ((T ⊗ W) ◁ m₁ ≫
          w ▷ (T ⊗ (V ⊗ T))) ⊗≫ g₃ ▷ (T ⊗ (T ⊗ (V ⊗ T))) ⊗≫ (E ⊗ Z) ◁ t₀ ▷ (V ⊗ T) ⊗≫
        E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ 𝟙 _ := by simp only [m₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (Q ⊗ T))) ⊗≫ (G ⊗ S) ◁ (t₁ ▷ Q ⊗≫
          T ◁ q₁) ▷ T ⊗≫ G ◁ (s ▷ Q ⊗≫ T ◁ g₂ ⊗≫ w ▷ V) ▷ (T ⊗ T) ⊗≫ (G ⊗ (W ⊗ T)) ◁ m₁ ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (V ⊗ T))) ⊗≫ (E ⊗ Z) ◁ t₀ ▷ (V ⊗ T) ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange s q₁, whisker_exchange w m₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (Q ⊗ T))) ⊗≫ (G ⊗ S) ◁ (t₁ ▷ Q ⊗≫ T ◁ q₁ ⊗≫
          q₀ ▷ T ⊗≫ 𝟙 (Q ⊗ (T ⊗ T))) ▷ T ⊗≫ G ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫ (G ⊗ W) ◁ (v ▷ (T ⊗ T) ≫
          (T ⊗ V) ◁ t₁) ⊗≫ (G ⊗ (W ⊗ T)) ◁ v ▷ T ⊗≫ g₃ ▷ (T ⊗ (T ⊗ (V ⊗ T))) ⊗≫
        (E ⊗ Z) ◁ t₀ ▷ (V ⊗ T) ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [hstar]; simp only [m₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (g₁ ▷ ((T ⊗ T) ⊗ Q) ≫ (G ⊗ S) ◁ m₂) ▷ T ⊗≫
        G ◁ ((S ⊗ Q) ◁ (t₁ ▷ T) ≫ g₂ ▷ ((T ⊗ T) ⊗ T)) ⊗≫ (G ⊗ (W ⊗ (V ⊗ T))) ◁ t₁ ⊗≫ ((G ⊗ W) ◁ m₃ ≫
          g₃ ▷ ((T ⊗ T) ⊗ V)) ▷ T ⊗≫ (E ⊗ Z) ◁ t₀ ▷ (V ⊗ T) ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [h₁, ← whisker_exchange v t₁]; simp only [m₂, m₃]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ F) ◁ m₂ ▷ T ⊗≫ g₁ ▷ (Q ⊗ (T ⊗ (T ⊗ T))) ⊗≫
        G ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫ ((G ⊗ W) ◁ m₄ ≫ g₃ ▷ (V ⊗ (T ⊗ (T ⊗ T)))) ⊗≫ (E ⊗ Z) ◁ (m₃ ⊗≫
          t₀ ▷ V) ▷ T ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange g₁ m₂, whisker_exchange g₂ (t₁ ▷ T), whisker_exchange g₃ m₃]
      simp only [m₄]; monoidal
    _ = _ := by
      rw [whisker_exchange g₃ m₄, h₂']
      simp only [m₄, m₂]
      monoidal

variable [BraidedCategory C]

/-- The inverse braiding of two products. -/
theorem braiding_inv_pair (X Y T S : C) :
    (β_ (Y ⊗ S) (X ⊗ T)).inv = 𝟙 _ ⊗≫ X ◁ (β_ Y T).inv ▷ S ⊗≫ (β_ Y X).inv ▷ (T ⊗ S) ⊗≫
      (Y ⊗ X) ◁ (β_ S T).inv ⊗≫ Y ◁ (β_ S X).inv ▷ T ⊗≫ 𝟙 _ := by
  rw [braiding_tensor_left_inv, braiding_tensor_right_inv, braiding_tensor_right_inv]
  monoidal

set_option maxHeartbeats 1000000 in
/-- **Two dressed coupons and a braiding** are a coupon of three strands beside a coupon of three
lines, when the strands slide over the coupons of the lines. -/
theorem dressed_two {f : T ⊗ F ⟶ F ⊗ T} {q₀ q₁ : T ⊗ Q ⟶ Q ⊗ T} {b : T ⊗ B ⟶ B ⊗ T}
    {v : V ⊗ T ⟶ T ⊗ V} {z : Z ⊗ T ⟶ T ⊗ Z} {t₀ t₁ : T ⊗ T ⟶ T ⊗ T} {g₁ : F ⊗ Q ⟶ B ⊗ Z}
    {g₂ : A ⊗ B ⟶ E ⊗ V} {c : V ⊗ Z ⟶ Z ⊗ V}
    (hstar : 𝟙 (T ⊗ (F ⊗ Q)) ⊗≫ T ◁ g₁ ⊗≫ b ▷ Z = 𝟙 _ ⊗≫ f ▷ Q ⊗≫ F ◁ q₁ ⊗≫ g₁ ▷ T ⊗≫ B ◁ z ⊗≫ 𝟙 _)
    (h₃ : 𝟙 (Z ⊗ (T ⊗ T)) ⊗≫ z ▷ T ⊗≫ T ◁ z ⊗≫ t₁ ▷ Z = Z ◁ t₁ ⊗≫ z ▷ T ⊗≫ T ◁ (β_ Z T).hom ⊗≫ 𝟙 _)
    (hc : c ▷ T ⊗≫ Z ◁ v ⊗≫ z ▷ V ⊗≫ 𝟙 (T ⊗ (Z ⊗ V)) = 𝟙 _ ⊗≫ V ◁ z ⊗≫ v ▷ Z ⊗≫ T ◁ (β_ Z V).inv) :
    (A ⊗ T) ◁ dressed q₀ g₁ t₀ z ⊗≫ dressed b g₂ t₁ v ▷ (Z ⊗ T) ⊗≫
        (E ⊗ T) ◁ (β_ (Z ⊗ T) (V ⊗ T)).inv =
      𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        ((A ◁ g₁ ⊗≫ g₂ ▷ Z ⊗≫ E ◁ c) ⊗ₘ (T ◁ t₀ ⊗≫ t₁ ▷ T ⊗≫ T ◁ (β_ T T).inv)) ⊗≫
        (E ⊗ Z) ◁ v ▷ (T ⊗ T) ⊗≫ (E ⊗ (Z ⊗ T)) ◁ (β_ T V).inv ▷ T ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫
        𝟙 _ := by
  simp only [dressed, tensorHom_def, braiding_inv_pair]
  let m₁ : Z ⊗ (T ⊗ T) ⟶ T ⊗ (Z ⊗ T) := Z ◁ t₀ ⊗≫ z ▷ T ⊗≫ 𝟙 _
  let m₂ : Z ⊗ (T ⊗ T) ⟶ (T ⊗ T) ⊗ Z := 𝟙 _ ⊗≫ z ▷ T ⊗≫ T ◁ z ⊗≫ 𝟙 _
  let m₃ : T ⊗ (T ⊗ T) ⟶ T ⊗ (T ⊗ T) := T ◁ t₀ ⊗≫ t₁ ▷ T ⊗≫ 𝟙 _
  let m₄ : (Z ⊗ V) ⊗ T ⟶ T ⊗ (Z ⊗ V) := 𝟙 _ ⊗≫ Z ◁ v ⊗≫ z ▷ V ⊗≫ 𝟙 _
  have h₃' : m₂ ⊗≫ t₁ ▷ Z = Z ◁ t₁ ⊗≫ z ▷ T ⊗≫ T ◁ (β_ Z T).hom ⊗≫ 𝟙 _ :=
    Eq.trans (by simp only [m₂]; monoidal) h₃
  calc
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ F)) ◁ q₀ ▷ T ⊗≫ (A ⊗ T) ◁ g₁ ▷ (T ⊗ T) ⊗≫ A ◁ ((T ⊗ B) ◁ m₁ ≫
          b ▷ (T ⊗ (Z ⊗ T))) ⊗≫ g₂ ▷ (T ⊗ (T ⊗ (Z ⊗ T))) ⊗≫ (E ⊗ V) ◁ t₁ ▷ (Z ⊗ T) ⊗≫
        E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).inv ▷ T ⊗≫
        (E ⊗ T) ◁ (β_ Z V).inv ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).inv ⊗≫
        (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by simp only [m₁]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ F)) ◁ q₀ ▷ T ⊗≫ A ◁ (𝟙 (T ⊗ (F ⊗ Q)) ⊗≫ T ◁ g₁ ⊗≫ b ▷ Z) ▷ (T ⊗ T) ⊗≫
        (A ⊗ (B ⊗ T)) ◁ m₁ ⊗≫ g₂ ▷ (T ⊗ (T ⊗ (Z ⊗ T))) ⊗≫ (E ⊗ V) ◁ t₁ ▷ (Z ⊗ T) ⊗≫
        E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).inv ▷ T ⊗≫
        (E ⊗ T) ◁ (β_ Z V).inv ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).inv ⊗≫
        (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange b m₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((T ⊗ F) ◁ q₀ ≫ f ▷ (Q ⊗ T)) ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        A ◁ g₁ ▷ (T ⊗ (T ⊗ T)) ⊗≫ (A ⊗ B) ◁ (z ▷ (T ⊗ T) ≫ (T ⊗ Z) ◁ t₀) ⊗≫ (A ⊗ (B ⊗ T)) ◁ z ▷ T ⊗≫
        g₂ ▷ (T ⊗ (T ⊗ (Z ⊗ T))) ⊗≫ (E ⊗ V) ◁ t₁ ▷ (Z ⊗ T) ⊗≫ E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫
        (E ⊗ (T ⊗ V)) ◁ (β_ Z T).inv ▷ T ⊗≫ (E ⊗ T) ◁ (β_ Z V).inv ▷ (T ⊗ T) ⊗≫
        (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).inv ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by
      rw [hstar]; simp only [m₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        A ◁ g₁ ▷ (T ⊗ (T ⊗ T)) ⊗≫ (A ⊗ (B ⊗ (Z ⊗ T))) ◁ t₀ ⊗≫ ((A ⊗ B) ◁ m₂ ≫
          g₂ ▷ ((T ⊗ T) ⊗ Z)) ▷ T ⊗≫ (E ⊗ V) ◁ t₁ ▷ (Z ⊗ T) ⊗≫ E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫
        (E ⊗ (T ⊗ V)) ◁ (β_ Z T).inv ▷ T ⊗≫ (E ⊗ T) ◁ (β_ Z V).inv ▷ (T ⊗ T) ⊗≫
        (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).inv ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange f q₀, ← whisker_exchange z t₀]; simp only [m₂]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        A ◁ g₁ ▷ (T ⊗ (T ⊗ T)) ⊗≫ ((A ⊗ B) ◁ (Z ◁ T ◁ t₀) ≫ g₂ ▷ (Z ⊗ (T ⊗ (T ⊗ T)))) ⊗≫
        (E ⊗ V) ◁ (m₂ ⊗≫ t₁ ▷ Z) ▷ T ⊗≫ E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).inv ▷ T ⊗≫
        (E ⊗ T) ◁ (β_ Z V).inv ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).inv ⊗≫
        (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange g₂ m₂]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        A ◁ g₁ ▷ (T ⊗ (T ⊗ T)) ⊗≫ g₂ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫ (E ⊗ (V ⊗ (Z ⊗ T))) ◁ t₀ ⊗≫
        (E ⊗ (V ⊗ Z)) ◁ t₁ ▷ T ⊗≫ (E ⊗ V) ◁ z ▷ (T ⊗ T) ⊗≫ E ◁ ((V ⊗ T) ◁ (β_ Z T).hom ≫
          v ▷ (T ⊗ Z)) ▷ T ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).inv ▷ T ⊗≫
        (E ⊗ T) ◁ (β_ Z V).inv ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).inv ⊗≫
        (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange g₂ (Z ◁ T ◁ t₀), h₃']; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        A ◁ g₁ ▷ (T ⊗ (T ⊗ T)) ⊗≫ g₂ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫ (E ⊗ (V ⊗ (Z ⊗ T))) ◁ t₀ ⊗≫
        (E ⊗ (V ⊗ Z)) ◁ t₁ ▷ T ⊗≫ (E ⊗ V) ◁ z ▷ (T ⊗ T) ⊗≫ E ◁ v ▷ (Z ⊗ (T ⊗ T)) ⊗≫
        (E ⊗ (T ⊗ V)) ◁ ((β_ Z T).hom ≫ (β_ Z T).inv) ▷ T ⊗≫ (E ⊗ T) ◁ (β_ Z V).inv ▷ (T ⊗ T) ⊗≫
        (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).inv ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange v (β_ Z T).hom]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        A ◁ g₁ ▷ (T ⊗ (T ⊗ T)) ⊗≫ g₂ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫ (E ⊗ (V ⊗ (Z ⊗ T))) ◁ t₀ ⊗≫
        (E ⊗ (V ⊗ Z)) ◁ t₁ ▷ T ⊗≫ E ◁ (𝟙 ((V ⊗ Z) ⊗ T) ⊗≫ V ◁ z ⊗≫ v ▷ Z ⊗≫
          T ◁ (β_ Z V).inv) ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).inv ⊗≫
        (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        A ◁ g₁ ▷ (T ⊗ (T ⊗ T)) ⊗≫ g₂ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫ E ◁ ((V ⊗ Z) ◁ m₃ ≫
          c ▷ (T ⊗ (T ⊗ T))) ⊗≫ E ◁ (m₄ ▷ (T ⊗ T) ≫ (T ⊗ (Z ⊗ V)) ◁ (β_ T T).inv) ⊗≫
        (E ⊗ (T ⊗ Z)) ◁ (β_ T V).inv ▷ T ⊗≫ 𝟙 _ := by
      rw [← hc]; simp only [m₃, m₄]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        A ◁ g₁ ▷ (T ⊗ (T ⊗ T)) ⊗≫ g₂ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫ E ◁ c ▷ (T ⊗ (T ⊗ T)) ⊗≫
        (E ⊗ (Z ⊗ V)) ◁ (T ◁ t₀ ⊗≫ t₁ ▷ T ⊗≫ T ◁ (β_ T T).inv) ⊗≫ (E ⊗ Z) ◁ v ▷ (T ⊗ T) ⊗≫
        E ◁ (z ▷ (V ⊗ T) ≫ (T ⊗ Z) ◁ (β_ T V).inv) ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange c m₃, ← whisker_exchange m₄]
      simp only [m₃, m₄]
      monoidal
    _ = _ := by
      rw [← whisker_exchange z]
      monoidal

end FurtherTheorems.GeneralisedOrbifolds
