/-
Endomorphisms given by pairs of feet in a braided monoidal category.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.Curl

/-!
# Dotted unknots as pairs of feet

A dotted unknot around a bundle of strands is a pair of feet: the strands end on the left foot and
go on from the right one.  So it is given by a state on the dual of the bundle and the bundle.  The
moves of dotted unknots follow from a few relations between such states, in every monoidal category.

## Main definitions

* `FurtherNotions.KirbyHandles.Feet.ringOf`: the endomorphism given by a pair of feet.
* `FurtherNotions.KirbyHandles.Feet.circle`: the first strand closed up.

## Main results

* `FurtherNotions.KirbyHandles.Feet.ringOf_comp`: morphisms pass a dotted unknot.
* `FurtherNotions.KirbyHandles.Feet.ringOf_slideOff`: a dotted unknot slides off strands which fill
  another one.
* `FurtherNotions.KirbyHandles.Feet.circle_ringOf`: a circle through a dotted unknot goes away with it.
* `FurtherNotions.KirbyHandles.Feet.ring_turn`: dotted unknots move along a maximum.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles.Feet

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L M X Y : C}

/-- The endomorphism given by a pair of feet: a bundle ends on the left foot and goes on from the
right foot. -/
def ringOf [ExactPairing L X] (F : 𝟙_ C ⟶ L ⊗ X) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ F ≫ (α_ X L X).inv ≫ ε_ L X ▷ X ≫ (λ_ X).hom

/-- A pair of feet is recovered from its endomorphism by the coevaluation. -/
@[reassoc]
theorem coevaluation_ringOf [ExactPairing L X] (F : 𝟙_ C ⟶ L ⊗ X) :
    η_ L X ≫ L ◁ ringOf F = F := by
  calc _ = 𝟙 _ ⊗≫ (η_ L X ▷ 𝟙_ C ≫ (L ⊗ X) ◁ F) ⊗≫ L ◁ ε_ L X ▷ X ⊗≫ 𝟙 _ := by
        rw [ringOf]
        monoidal
    _ = 𝟙 _ ⊗≫ F ⊗≫ (η_ L X ▷ L ⊗≫ L ◁ ε_ L X) ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

/-- Morphisms are equal when they are equal after the coevaluation. -/
theorem eq_of_coevaluation [ExactPairing L X] {f g : X ⟶ Y}
    (h : η_ L X ≫ L ◁ f = η_ L X ≫ L ◁ g) : f = g := by
  have e : ∀ k : X ⟶ Y, k = 𝟙 _ ⊗≫ X ◁ (η_ L X ≫ L ◁ k) ⊗≫ ε_ L X ▷ Y ⊗≫ 𝟙 _ := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ X ◁ η_ L X ⊗≫ ((X ⊗ L) ◁ k ≫ ε_ L X ▷ Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ η_ L X ⊗≫ ε_ L X ▷ X) ⊗≫ k ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.coevaluation_evaluation'']
          monoidal
  rw [e f, e g, h]

/-- A morphism passes from above to below a dotted unknot when it can be pushed from the right feet
to the left ones. -/
theorem ringOf_comp [ExactPairing L X] [ExactPairing M Y] (F : 𝟙_ C ⟶ L ⊗ X) (G : 𝟙_ C ⟶ M ⊗ Y)
    (f : X ⟶ Y) (g : M ⟶ L) (h : η_ L X ≫ L ◁ f = η_ M Y ≫ g ▷ Y)
    (hF : F ≫ L ◁ f = G ≫ g ▷ Y) : ringOf F ≫ f = f ≫ ringOf G := by
  refine eq_of_coevaluation (L := L) ?_
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    coevaluation_ringOf_assoc F, reassoc_of% h, ← whisker_exchange, coevaluation_ringOf_assoc G, hF]

/-- A morphism above a dotted unknot is a morphism on the right feet. -/
theorem ringOf_comp_end [ExactPairing L X] (F : 𝟙_ C ⟶ L ⊗ X) (f : X ⟶ X) :
    ringOf F ≫ f = ringOf (F ≫ L ◁ f) := by
  calc _ = 𝟙 _ ⊗≫ X ◁ F ⊗≫ (ε_ L X ▷ X ≫ 𝟙_ C ◁ f) ⊗≫ 𝟙 _ := by
        rw [ringOf]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, ringOf]
        monoidal

/-- Strands which may cross the bundle on the right feet in two ways may do so above the dotted
unknot. -/
theorem ringOf_whiskerRight_comp {A S : C} [ExactPairing A A] [ExactPairing S S]
    (F : 𝟙_ C ⟶ A ⊗ A) {f g : A ⊗ S ⟶ S ⊗ A}
    (h : (F ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ η_ S S) ≫ (α_ A A (S ⊗ S)).hom ≫
        A ◁ ((α_ A S S).inv ≫ f ▷ S) =
      (F ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ η_ S S) ≫ (α_ A A (S ⊗ S)).hom ≫
        A ◁ ((α_ A S S).inv ≫ g ▷ S)) :
    ringOf F ▷ S ≫ f = ringOf F ▷ S ≫ g := by
  have e : ∀ k : A ⊗ S ⟶ S ⊗ A, ringOf F ▷ S ≫ k =
      𝟙 _ ⊗≫ A ◁ ((F ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ η_ S S) ≫ (α_ A A (S ⊗ S)).hom ≫
        A ◁ ((α_ A S S).inv ≫ k ▷ S)) ▷ S ⊗≫ ε_ A A ▷ (S ⊗ A ⊗ S ⊗ S) ⊗≫
          (S ⊗ A) ◁ ε_ S S ⊗≫ 𝟙 _ := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ A ◁ (F ⊗≫ (A ⊗ A) ◁ η_ S S) ▷ S ⊗≫
          ((A ⊗ A) ◁ (k ▷ (S ⊗ S)) ≫ ε_ A A ▷ ((S ⊗ A) ⊗ S ⊗ S)) ⊗≫
            (S ⊗ A) ◁ ε_ S S ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ F ▷ S ⊗≫ ((A ⊗ A) ◁ (A ◁ η_ S S ▷ S) ≫ ε_ A A ▷ (A ⊗ (S ⊗ S) ⊗ S)) ⊗≫
            (k ▷ (S ⊗ S) ≫ (S ⊗ A) ◁ ε_ S S) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ F ⊗≫ ε_ A A ▷ A) ▷ S ⊗≫ A ◁ η_ S S ▷ S ⊗≫
            (k ▷ (S ⊗ S) ≫ (S ⊗ A) ◁ ε_ S S) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ F ⊗≫ ε_ A A ▷ A) ▷ S ⊗≫ A ◁ (η_ S S ▷ S ⊗≫ S ◁ ε_ S S) ⊗≫ k := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'', ringOf]
          monoidal
  rw [e f, e g, h]

/-- A dotted unknot around two bundles slides off the second one when that fills another dotted
unknot. -/
theorem ringOf_slideOff {A B : C} [ExactPairing A A] [ExactPairing B B] (a : 𝟙_ C ⟶ A ⊗ A)
    (b : 𝟙_ C ⟶ B ⊗ B) (c : 𝟙_ C ⟶ (B ⊗ A) ⊗ (A ⊗ B))
    (h : b ⊗≫ (B ⊗ B) ◁ c ⊗≫ B ◁ ε_ B B ▷ (A ⊗ A ⊗ B) ⊗≫ 𝟙 (B ⊗ A ⊗ A ⊗ B) =
      b ⊗≫ B ◁ a ▷ B ⊗≫ 𝟙 (B ⊗ A ⊗ A ⊗ B)) :
    A ◁ ringOf b ≫ ringOf c = (ringOf a ⊗ₘ ringOf b) := by
  refine eq_of_coevaluation (L := B ⊗ A) (X := A ⊗ B) ?_
  calc _ = η_ B B ⊗≫ B ◁ (η_ A A ▷ B ≫ (A ⊗ A) ◁ ringOf b) ⊗≫ (B ⊗ A) ◁ ringOf c := by
        rw [ExactPairing.tensor_coevaluation]
        monoidal
    _ = (η_ B B ≫ B ◁ ringOf b) ⊗≫ B ◁ (η_ A A ▷ B) ⊗≫ (B ⊗ A) ◁ ringOf c := by
        rw [← whisker_exchange]
        monoidal
    _ = b ⊗≫ B ◁ (η_ A A ▷ (B ⊗ 𝟙_ C) ≫ (A ⊗ A) ◁ (B ◁ c ⊗≫ ε_ B B ▷ (A ⊗ A ⊗ B))) ⊗≫
        B ◁ A ◁ ε_ A A ▷ (A ⊗ B) ⊗≫ 𝟙 _ := by
        rw [coevaluation_ringOf, ringOf, ExactPairing.tensor_evaluation]
        monoidal
    _ = (b ⊗≫ (B ⊗ B) ◁ c ⊗≫ B ◁ ε_ B B ▷ (A ⊗ A ⊗ B) ⊗≫ 𝟙 (B ⊗ A ⊗ A ⊗ B)) ⊗≫
        B ◁ (η_ A A ▷ A ⊗≫ A ◁ ε_ A A) ▷ (A ⊗ B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = b ⊗≫ B ◁ a ▷ B ⊗≫ 𝟙 _ := by
        rw [h, ExactPairing.evaluation_coevaluation'']
        monoidal
    _ = (η_ B B ≫ B ◁ ringOf b) ⊗≫ B ◁ (η_ A A ≫ A ◁ ringOf a) ▷ B ⊗≫ 𝟙 _ := by
        rw [coevaluation_ringOf, coevaluation_ringOf]
    _ = η_ B B ⊗≫ B ◁ (𝟙_ C ◁ ringOf b ≫ (η_ A A ≫ A ◁ ringOf a) ▷ B) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [whisker_exchange, ExactPairing.tensor_coevaluation, tensorHom_def]
        monoidal

/-- The same when the feet of the larger dotted unknot stand to the right of those of the other one,
and the strands are reordered by `s` and `t`. -/
theorem ringOf_slideOff_of_braiding [BraidedCategory C] {A B : C} [ExactPairing A A]
    [ExactPairing B B] (a : 𝟙_ C ⟶ A ⊗ A) (b : 𝟙_ C ⟶ B ⊗ B) (c : 𝟙_ C ⟶ (B ⊗ A) ⊗ (B ⊗ A))
    {s : A ⊗ B ⟶ B ⊗ A} {t : B ⊗ A ⟶ A ⊗ B} (hst : s ≫ t = 𝟙 (A ⊗ B))
    (h : (b ≫ (ρ_ (B ⊗ B)).inv ≫ (B ⊗ B) ◁ c) ≫ (α_ B B _).hom ≫
        B ◁ ((α_ B (B ⊗ A) (B ⊗ A)).inv ≫
          ((α_ B B A).inv ≫ ε_ B B ▷ A ≫ (λ_ A).hom) ▷ (B ⊗ A)) =
      (b ≫ (ρ_ (B ⊗ B)).inv ≫ (B ⊗ B) ◁ a) ≫ (α_ B B (A ⊗ A)).hom ≫
        B ◁ ((β_ B (A ⊗ A)).hom ≫ (α_ A A B).hom ≫ A ◁ s)) :
    A ◁ ringOf b ≫ ringOf (c ≫ (B ⊗ A) ◁ t) = (ringOf a ⊗ₘ ringOf b) := by
  refine ringOf_slideOff _ _ _ ?_
  calc _ = b ⊗≫ (B ⊗ B) ◁ c ⊗≫ B ◁ ((B ⊗ B) ◁ (A ◁ t) ≫ ε_ B B ▷ (A ⊗ A ⊗ B)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = ((b ≫ (ρ_ (B ⊗ B)).inv ≫ (B ⊗ B) ◁ c) ≫ (α_ B B _).hom ≫
        B ◁ ((α_ B (B ⊗ A) (B ⊗ A)).inv ≫
          ((α_ B B A).inv ≫ ε_ B B ▷ A ≫ (λ_ A).hom) ▷ (B ⊗ A))) ⊗≫ B ◁ A ◁ t ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = b ⊗≫ B ◁ (B ◁ a ≫ (β_ B (A ⊗ A)).hom) ⊗≫ B ◁ A ◁ (s ≫ t) ⊗≫ 𝟙 _ := by
        rw [h]
        monoidal
    _ = _ := by
        rw [hst, BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal

variable {S : C} [ExactPairing S S]

/-- A morphism with its first strand closed up on the left. -/
def circle {A B : C} (f : S ⊗ A ⟶ S ⊗ B) : A ⟶ B :=
  𝟙 _ ⊗≫ η_ S S ▷ A ⊗≫ S ◁ f ⊗≫ ε_ S S ▷ B ⊗≫ 𝟙 _

/-- A dotted unknot goes away together with a circle which runs once through it. -/
theorem circle_ringOf {A : C} [ExactPairing A A] (c : 𝟙_ C ⟶ (A ⊗ S) ⊗ (S ⊗ A))
    (h : c ⊗≫ A ◁ ε_ S S ▷ A ⊗≫ 𝟙 (A ⊗ A) = η_ A A) : circle (ringOf c) = 𝟙 A := by
  refine eq_of_coevaluation (L := A) (X := A) ?_
  calc _ = (η_ (A ⊗ S) (S ⊗ A) ≫ (A ⊗ S) ◁ ringOf c) ⊗≫ A ◁ ε_ S S ▷ A ⊗≫ 𝟙 (A ⊗ A) := by
        rw [ExactPairing.tensor_coevaluation, circle]
        monoidal
    _ = _ := by
        rw [coevaluation_ringOf, h]
        monoidal

variable [BraidedCategory C] (hS : Curl.curlRight S = Curl.curlLeft S)
include hS

/-- A coupon which passes curls moves once round the circle. -/
theorem circle_comp {A B : C} (f : S ⊗ A ⟶ S ⊗ B) (h : S ⟶ S)
    (hh : h ≫ Curl.curlRight S = Curl.curlRight S ≫ h) :
    circle (f ≫ h ▷ B) = circle (h ▷ A ≫ f) := by
  let k : S ⟶ S := 𝟙 _ ⊗≫ S ◁ η_ S S ⊗≫ (S ◁ h ≫ ε_ S S) ▷ S ⊗≫ 𝟙 _
  have hk : k ▷ S ≫ ε_ S S = S ◁ h ≫ ε_ S S :=
    calc _ = 𝟙 _ ⊗≫ S ◁ η_ S S ▷ S ⊗≫ ((S ◁ h ≫ ε_ S S) ▷ (S ⊗ S) ≫ 𝟙_ C ◁ ε_ S S) ⊗≫ 𝟙 _ := by
          simp only [k]
          monoidal
      _ = 𝟙 _ ⊗≫ S ◁ (η_ S S ▷ S ⊗≫ S ◁ ε_ S S) ⊗≫ S ◁ h ≫ ε_ S S := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  have hk' : h ▷ S ≫ ε_ S S = S ◁ k ≫ ε_ S S := by
    have e := Curl.braiding_curl_evaluation hS
    have t := Curl.curl_turn hS
    symm
    calc _ = S ◁ k ≫ (β_ S S).hom ≫ Curl.curlRight S ▷ S ≫ ε_ S S := by rw [e]
      _ = (β_ S S).hom ≫ k ▷ S ≫ S ◁ Curl.curlRight S ≫ ε_ S S := by
          rw [BraidedCategory.braiding_naturality_right_assoc, t]
      _ = (β_ S S).hom ≫ S ◁ (Curl.curlRight S ≫ h) ≫ ε_ S S := by
          rw [← whisker_exchange_assoc, hk, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = h ▷ S ≫ (β_ S S).hom ≫ Curl.curlRight S ▷ S ≫ ε_ S S := by
          rw [← hh, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← t,
            BraidedCategory.braiding_naturality_left_assoc]
      _ = _ := by rw [e]
  have hη := ExactPairing.coevaluation_turn k h hk'
  calc _ = 𝟙 _ ⊗≫ η_ S S ▷ A ⊗≫ S ◁ f ⊗≫ (S ◁ h ≫ ε_ S S) ▷ B ⊗≫ 𝟙 _ := by
        rw [circle]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ S S ▷ A ⊗≫ (S ◁ f ≫ k ▷ (S ⊗ B)) ⊗≫ ε_ S S ▷ B ⊗≫ 𝟙 _ := by
        rw [← hk]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ S S ≫ k ▷ S) ▷ A ⊗≫ S ◁ f ⊗≫ ε_ S S ▷ B ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [hη, circle]
        monoidal

/-- Dotted unknots `R` move along a maximum, when they pass crossings, maxima and curls, slide off
filled bundles, and go away with a circle which runs through them once. -/
theorem ring_turn {A : C} [ExactPairing A A] (R : ∀ X : C, X ⟶ X)
    (slide : ∀ X Y, X ◁ R Y ≫ R (X ⊗ Y) = (R X ⊗ₘ R Y))
    (cross : ∀ X Y, R (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ R (Y ⊗ X))
    (cap : R ((S ⊗ A) ⊗ A) ≫ (α_ S A A).hom ≫ S ◁ ε_ A A ≫ (ρ_ S).hom =
      ((α_ S A A).hom ≫ S ◁ ε_ A A ≫ (ρ_ S).hom) ≫ R S)
    (unit : R (S ⊗ 𝟙_ C) ≫ (ρ_ S).hom = (ρ_ S).hom ≫ R S)
    (kink : R S ≫ Curl.curlRight S = Curl.curlRight S ≫ R S)
    (erase : ∀ X, circle (R (S ⊗ X)) = 𝟙 X) :
    R A ▷ A ≫ ε_ A A = A ◁ R A ≫ ε_ A A := by
  have slide' : ∀ X Y, R X ▷ Y ≫ R (X ⊗ Y) = (R X ⊗ₘ R Y) := fun X Y => by
    rw [← cancel_mono (β_ X Y).hom, Category.assoc, cross,
      BraidedCategory.braiding_naturality_left_assoc, slide, ← BraidedCategory.braiding_naturality]
  have loop : η_ S S ≫ S ◁ R S ≫ ε_ S S = 𝟙 (𝟙_ C) := by
    have e : R (S ⊗ 𝟙_ C) = (ρ_ S).hom ≫ R S ≫ (ρ_ S).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, unit]
    rw [← erase (𝟙_ C), e, circle]
    monoidal
  let T : ((S ⊗ A) ⊗ A ⟶ S) → (A ⊗ A ⟶ 𝟙_ C) := fun g =>
    𝟙 _ ⊗≫ η_ S S ▷ (A ⊗ A) ⊗≫ S ◁ g ⊗≫ ε_ S S
  have h₁ : T ((R (S ⊗ A) ⊗ₘ R A) ≫ (α_ S A A).hom ≫ S ◁ ε_ A A ≫ (ρ_ S).hom) =
      A ◁ R A ≫ ε_ A A := by
    rw [← slide, Category.assoc, cap]
    calc _ = 𝟙 _ ⊗≫ η_ S S ▷ (A ⊗ A) ⊗≫ ((S ⊗ S) ◁ (A ◁ R A ≫ ε_ A A) ≫
          (S ◁ R S ≫ ε_ S S) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          simp only [T]
          monoidal
      _ = 𝟙 _ ⊗≫ (η_ S S ≫ S ◁ R S ≫ ε_ S S) ▷ (A ⊗ A) ⊗≫ A ◁ R A ≫ ε_ A A := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [loop]
          monoidal
  have h₂ : T ((R (S ⊗ A) ⊗ₘ R A) ≫ (α_ S A A).hom ≫ S ◁ ε_ A A ≫ (ρ_ S).hom) =
      R A ▷ A ≫ ε_ A A := by
    rw [← slide', Category.assoc, cap]
    calc _ = 𝟙 _ ⊗≫ η_ S S ▷ (A ⊗ A) ⊗≫ S ◁ R (S ⊗ A) ▷ A ⊗≫
          (S ◁ (S ◁ ε_ A A ≫ R S ▷ 𝟙_ C)) ⊗≫ ε_ S S ⊗≫ 𝟙 _ := by
          simp only [T]
          monoidal
      _ = 𝟙 _ ⊗≫ η_ S S ▷ (A ⊗ A) ⊗≫ S ◁ (R (S ⊗ A) ≫ R S ▷ A) ▷ A ⊗≫
          ((S ⊗ S) ◁ ε_ A A ≫ ε_ S S ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = circle (R (S ⊗ A) ≫ R S ▷ A) ▷ A ≫ ε_ A A := by
          rw [whisker_exchange, circle]
          monoidal
      _ = (𝟙 _ ⊗≫ (η_ S S ≫ S ◁ R S) ▷ A ⊗≫ ((S ⊗ S) ◁ R A ≫ ε_ S S ▷ A) ⊗≫ 𝟙 _) ▷ A ≫
          ε_ A A := by
          rw [circle_comp hS _ _ kink, slide', circle, tensorHom_def]
          monoidal
      _ = (𝟙 _ ⊗≫ (η_ S S ≫ S ◁ R S ≫ ε_ S S) ▷ A ⊗≫ R A) ▷ A ≫ ε_ A A := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [loop]
          monoidal
  rw [← h₂, h₁]

end FurtherNotions.KirbyHandles.Feet
