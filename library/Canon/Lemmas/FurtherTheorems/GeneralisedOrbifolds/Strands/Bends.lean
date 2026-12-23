/-
Dressed coupons with bent legs.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.OneFour

/-!
# Dressed coupons with bent legs

A dressed coupon of two lines with strands, one input and one output of which are bent, is a bent
coupon of the strands beside a bent coupon of the lines, once the strands are moved to the left of
the lines.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.bendTop`, `bendBottom`: coupons with bent legs.
* `FurtherTheorems.GeneralisedOrbifolds.nestedCup`, `nestedCap`: turns of a line with a strand.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.bendTop_dressed`, `bendBottom_dressed`: dressed coupons with
  bent legs.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P P' P₁ P₁' Q Q' Q₁ Q₁' T T' : C}

/-- A coupon with its first output bent down and its second input bent up. -/
def bendTop (e : P₁' ⊗ P₁ ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ Q ⊗ Q') (f : P ⊗ Q ⟶ P₁ ⊗ Q₁) :
    P₁' ⊗ P ⟶ Q₁ ⊗ Q' :=
  𝟙 _ ⊗≫ (P₁' ⊗ P) ◁ c ⊗≫ P₁' ◁ f ▷ Q' ⊗≫ e ▷ (Q₁ ⊗ Q') ⊗≫ 𝟙 _

/-- A coupon with its first input bent up and its second output bent down. -/
def bendBottom (e : Q₁ ⊗ Q₁' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ P' ⊗ P) (f : P ⊗ Q ⟶ P₁ ⊗ Q₁) :
    Q ⊗ Q₁' ⟶ P' ⊗ P₁ :=
  𝟙 _ ⊗≫ c ▷ (Q ⊗ Q₁') ⊗≫ P' ◁ f ▷ Q₁' ⊗≫ (P' ⊗ P₁) ◁ e ⊗≫ 𝟙 _

/-- The turn of a line with a strand on its left: the turn of the strand around that of the
line. -/
def nestedCup (c : 𝟙_ C ⟶ Q ⊗ Q') (d : 𝟙_ C ⟶ T ⊗ T') : 𝟙_ C ⟶ (Q ⊗ T) ⊗ (T' ⊗ Q') :=
  c ⊗≫ Q ◁ d ▷ Q' ⊗≫ 𝟙 _

/-- The turn back of a line with a strand on its left: that of the strand inside that of the
line. -/
def nestedCap (e : P₁' ⊗ P₁ ⟶ 𝟙_ C) (d : T' ⊗ T ⟶ 𝟙_ C) : (T' ⊗ P₁') ⊗ (P₁ ⊗ T) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ T' ◁ e ▷ T ⊗≫ d

/-- **A dressed coupon with bent legs** is a bent coupon of the strands beside one of the lines. -/
theorem bendTop_dressed {e : P₁' ⊗ P₁ ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ Q ⊗ Q'} {e' : T' ⊗ T ⟶ 𝟙_ C}
    {d : 𝟙_ C ⟶ T ⊗ T'} {b : T ⊗ Q ⟶ Q ⊗ T} {g : P ⊗ Q ⟶ P₁ ⊗ Q₁} {v : T ⊗ T ⟶ T ⊗ T}
    {s : Q₁ ⊗ T ⟶ T ⊗ Q₁} {x y : Q' ⊗ T ⟶ T ⊗ Q'} {l : Q' ⊗ T' ⟶ T' ⊗ Q'} {w : Q ⊗ T ⟶ Q ⊗ T}
    {w' : T' ⊗ Q' ⟶ T' ⊗ Q'} {k₁ : T' ⊗ Q₁ ⟶ Q₁ ⊗ T'} {k' : T' ⊗ Q' ⟶ Q' ⊗ T'} {m : T' ⊗ P ⟶ P ⊗ T'}
    {m' : T' ⊗ P₁' ⟶ P₁' ⊗ T'}
    (h₁ : 𝟙 (𝟙_ C) ⊗≫ c ⊗≫ Q ◁ d ▷ Q' ⊗≫ (Q ⊗ T) ◁ w' ⊗≫ 𝟙 (Q ⊗ (T ⊗ (T' ⊗ Q'))) =
      𝟙 (𝟙_ C) ⊗≫ c ⊗≫ Q ◁ d ▷ Q' ⊗≫ w ▷ (T' ⊗ Q') ⊗≫ 𝟙 (Q ⊗ (T ⊗ (T' ⊗ Q'))))
    (h₂ : 𝟙 (T ⊗ (Q ⊗ T)) ⊗≫ T ◁ w ⊗≫ b ▷ T ⊗≫ Q ◁ v ⊗≫ 𝟙 (Q ⊗ (T ⊗ T)) =
      𝟙 (T ⊗ (Q ⊗ T)) ⊗≫ b ▷ T ⊗≫ Q ◁ v ⊗≫ 𝟙 (Q ⊗ (T ⊗ T)))
    (h₃ : 𝟙 Q' ⊗≫ Q' ◁ d ⊗≫ y ▷ T' ⊗≫ T ◁ l ⊗≫ 𝟙 (T ⊗ (T' ⊗ Q')) =
      𝟙 Q' ⊗≫ d ▷ Q' ⊗≫ T ◁ w' ⊗≫ 𝟙 (T ⊗ (T' ⊗ Q')))
    (h₄ : 𝟙 T ⊗≫ T ◁ c ⊗≫ b ▷ Q' ⊗≫ 𝟙 (Q ⊗ (T ⊗ Q')) =
      𝟙 T ⊗≫ c ▷ T ⊗≫ Q ◁ x ⊗≫ 𝟙 (Q ⊗ (T ⊗ Q')))
    (h₅ : 𝟙 (Q' ⊗ (T ⊗ T)) ⊗≫ x ▷ T ⊗≫ T ◁ y ⊗≫ v ▷ Q' ⊗≫ 𝟙 (T ⊗ (T ⊗ Q')) =
      𝟙 (Q' ⊗ (T ⊗ T)) ⊗≫ Q' ◁ v ⊗≫ y ▷ T ⊗≫ T ◁ x ⊗≫ 𝟙 (T ⊗ (T ⊗ Q')))
    (h₆ : 𝟙 (T' ⊗ (Q₁ ⊗ T)) ⊗≫ T' ◁ s ⊗≫ e' ▷ Q₁ ⊗≫ 𝟙 Q₁ =
      𝟙 (T' ⊗ (Q₁ ⊗ T)) ⊗≫ k₁ ▷ T ⊗≫ Q₁ ◁ e' ⊗≫ 𝟙 Q₁)
    (h₇ : 𝟙 (T' ⊗ (Q' ⊗ T)) ⊗≫ T' ◁ y ⊗≫ e' ▷ Q' ⊗≫ 𝟙 Q' =
      𝟙 (T' ⊗ (Q' ⊗ T)) ⊗≫ k' ▷ T ⊗≫ Q' ◁ e' ⊗≫ 𝟙 Q')
    (h₈ : 𝟙 (T' ⊗ (P₁' ⊗ P)) ⊗≫ T' ◁ (bendTop e c g) ⊗≫ k₁ ▷ Q' ⊗≫ Q₁ ◁ k' ⊗≫ 𝟙 (Q₁ ⊗ (Q' ⊗ T')) =
      𝟙 (T' ⊗ (P₁' ⊗ P)) ⊗≫ m' ▷ P ⊗≫ P₁' ◁ m ⊗≫ (bendTop e c g) ▷ T' ⊗≫ 𝟙 (Q₁ ⊗ (Q' ⊗ T'))) :
    bendTop (nestedCap e e') (nestedCup c d) (dressed b g v s) =
      𝟙 _ ⊗≫ m' ▷ (P ⊗ T) ⊗≫ P₁' ◁ m ▷ T ⊗≫ (bendTop e c g ⊗ₘ bendTop e' d v) ⊗≫ Q₁ ◁ x ▷ T' ⊗≫
        (Q₁ ⊗ T) ◁ l ⊗≫ 𝟙 _ := by
  have hG : 𝟙 (P₁' ⊗ P) ⊗≫ (P₁' ⊗ P) ◁ c ⊗≫ P₁' ◁ g ▷ Q' ⊗≫ e ▷ (Q₁ ⊗ Q') ⊗≫ 𝟙 (Q₁ ⊗ Q') =
      𝟙 (P₁' ⊗ P) ⊗≫ bendTop e c g ⊗≫ 𝟙 (Q₁ ⊗ Q') := by
    simp only [bendTop]; monoidal
  generalize bendTop e c g = G at h₈ hG ⊢
  simp only [bendTop, dressed, tensorHom_def, nestedCup, nestedCap]
  calc
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ T))) ◁ c ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (T ⊗ Q)))) ◁ d ▷ Q' ⊗≫
        (T' ⊗ (P₁' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ (T' ⊗ P₁') ◁ (g ▷ (T ⊗ T) ≫
          (P₁ ⊗ Q₁) ◁ v) ▷ (T' ⊗ Q') ⊗≫ (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ T))) ◁ c ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (T ⊗ Q)))) ◁ d ▷ Q' ⊗≫
        (T' ⊗ (P₁' ⊗ P)) ◁ (𝟙 (T ⊗ (Q ⊗ T)) ⊗≫ b ▷ T ⊗≫ Q ◁ v ⊗≫
          𝟙 (Q ⊗ (T ⊗ T))) ▷ (T' ⊗ Q') ⊗≫ (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫
        e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ T))) ◁ (𝟙 (𝟙_ C) ⊗≫ c ⊗≫ Q ◁ d ▷ Q' ⊗≫ w ▷ (T' ⊗ Q') ⊗≫
          𝟙 (Q ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ v ▷ (T' ⊗ Q') ⊗≫ (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫
        e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [← h₂]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ T))) ◁ c ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (T ⊗ Q)))) ◁ (𝟙 Q' ⊗≫ d ▷ Q' ⊗≫
          T ◁ w' ⊗≫ 𝟙 (T ⊗ (T' ⊗ Q'))) ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ v ▷ (T' ⊗ Q') ⊗≫ (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫
        e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [← h₁]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ T))) ◁ c ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ ((T ⊗ Q) ◁ (Q' ◁ d ⊗≫
            y ▷ T' ⊗≫ T ◁ l) ≫ b ▷ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ v ▷ (T' ⊗ Q') ⊗≫ (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫
        e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [← h₃]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ (𝟙 T ⊗≫ T ◁ c ⊗≫ b ▷ Q' ⊗≫ 𝟙 (Q ⊗ (T ⊗ Q'))) ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (T ⊗ Q'))))) ◁ d ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ T)))) ◁ y ▷ T' ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (T ⊗ T))))) ◁ l ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ v ▷ (T' ⊗ Q') ⊗≫
        (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ (x ▷ 𝟙_ C ≫
          (T ⊗ Q') ◁ d) ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ T)))) ◁ y ▷ T' ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (T ⊗ T))))) ◁ l ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ v ▷ (T' ⊗ Q') ⊗≫
        (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [h₄]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ x ▷ (T ⊗ T') ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ T)))) ◁ y ▷ T' ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ ((T ⊗ T) ◁ l ≫ v ▷ (T' ⊗ Q')) ⊗≫
        (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ (𝟙 (Q' ⊗ (T ⊗ T)) ⊗≫ x ▷ T ⊗≫ T ◁ y ⊗≫ v ▷ Q' ⊗≫
          𝟙 (T ⊗ (T ⊗ Q'))) ▷ T' ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (T ⊗ T))))) ◁ l ⊗≫
        (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ (T' ⊗ (P₁' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        T' ◁ e ▷ (T ⊗ (Q₁ ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ Q')))) ◁ v ▷ T' ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ y ▷ (T ⊗ T') ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ T)))) ◁ x ▷ T' ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (T ⊗ T))))) ◁ l ⊗≫
        (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ T' ◁ ((P₁' ⊗ P₁) ◁ s ≫
          e ▷ (T ⊗ Q₁)) ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ e' ▷ (Q₁ ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [h₅]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ Q')))) ◁ v ▷ T' ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ Q))) ◁ y ▷ (T ⊗ T') ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ T)))) ◁ x ▷ T' ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (T ⊗ T))))) ◁ l ⊗≫
        (T' ⊗ P₁') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ T' ◁ e ▷ (Q₁ ⊗ (T ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫
        (𝟙 (T' ⊗ (Q₁ ⊗ T)) ⊗≫ T' ◁ s ⊗≫ e' ▷ Q₁ ⊗≫ 𝟙 Q₁) ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ Q')))) ◁ v ▷ T' ⊗≫ (T' ⊗ P₁') ◁ ((P ⊗ Q) ◁ (y ▷ (T ⊗ T') ⊗≫
            T ◁ x ▷ T' ⊗≫ (T ⊗ T) ◁ l) ≫ g ▷ ((T ⊗ T) ⊗ (T' ⊗ Q'))) ⊗≫
        T' ◁ e ▷ (Q₁ ⊗ (T ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ k₁ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        Q₁ ◁ e' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [h₆]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ Q')))) ◁ v ▷ T' ⊗≫ (T' ⊗ P₁') ◁ g ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        T' ◁ (((P₁' ⊗ P₁) ⊗ Q₁) ◁ (y ▷ (T ⊗ T') ⊗≫ T ◁ x ▷ T' ⊗≫ (T ⊗ T) ◁ l) ≫
          (e ▷ Q₁) ▷ ((T ⊗ T) ⊗ (T' ⊗ Q'))) ⊗≫ k₁ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        Q₁ ◁ e' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ Q')))) ◁ v ▷ T' ⊗≫ (T' ⊗ P₁') ◁ g ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        T' ◁ e ▷ (Q₁ ⊗ (Q' ⊗ (T ⊗ (T ⊗ T')))) ⊗≫ ((T' ⊗ Q₁) ◁ (y ▷ (T ⊗ T') ⊗≫ T ◁ x ▷ T' ⊗≫
            (T ⊗ T) ◁ l) ≫ k₁ ▷ ((T ⊗ T) ⊗ (T' ⊗ Q'))) ⊗≫ Q₁ ◁ e' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ Q')))) ◁ v ▷ T' ⊗≫ (T' ⊗ P₁') ◁ g ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        T' ◁ e ▷ (Q₁ ⊗ (Q' ⊗ (T ⊗ (T ⊗ T')))) ⊗≫ k₁ ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (Q₁ ⊗ T') ◁ y ▷ (T ⊗ T') ⊗≫ Q₁ ◁ ((T' ⊗ T) ◁ (x ▷ T' ⊗≫ T ◁ l) ≫
          e' ▷ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ (Q' ⊗ T))))) ◁ d ⊗≫
        (T' ⊗ (P₁' ⊗ (P ⊗ (Q ⊗ Q')))) ◁ v ▷ T' ⊗≫ (T' ⊗ P₁') ◁ g ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        T' ◁ e ▷ (Q₁ ⊗ (Q' ⊗ (T ⊗ (T ⊗ T')))) ⊗≫ k₁ ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        Q₁ ◁ (𝟙 (T' ⊗ (Q' ⊗ T)) ⊗≫ T' ◁ y ⊗≫ e' ▷ Q' ⊗≫ 𝟙 Q') ▷ (T ⊗ T') ⊗≫ Q₁ ◁ x ▷ T' ⊗≫
        (Q₁ ⊗ T) ◁ l ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ P₁') ◁ (((P ⊗ Q) ⊗ Q') ◁ (T ◁ d ⊗≫ v ▷ T') ≫
          (g ▷ Q') ▷ ((T ⊗ T) ⊗ T')) ⊗≫ T' ◁ e ▷ (Q₁ ⊗ (Q' ⊗ (T ⊗ (T ⊗ T')))) ⊗≫
        k₁ ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ Q₁ ◁ k' ▷ (T ⊗ (T ⊗ T')) ⊗≫ (Q₁ ⊗ Q') ◁ e' ▷ (T ⊗ T') ⊗≫
        Q₁ ◁ x ▷ T' ⊗≫ (Q₁ ⊗ T) ◁ l ⊗≫ 𝟙 _ := by
      rw [h₇]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ (P₁' ⊗ P)) ◁ c ▷ T ⊗≫ (T' ⊗ P₁') ◁ g ▷ (Q' ⊗ T) ⊗≫
        T' ◁ (((P₁' ⊗ P₁) ⊗ (Q₁ ⊗ Q')) ◁ (T ◁ d ⊗≫ v ▷ T') ≫
          (e ▷ (Q₁ ⊗ Q')) ▷ ((T ⊗ T) ⊗ T')) ⊗≫ k₁ ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        Q₁ ◁ k' ▷ (T ⊗ (T ⊗ T')) ⊗≫ (Q₁ ⊗ Q') ◁ e' ▷ (T ⊗ T') ⊗≫ Q₁ ◁ x ▷ T' ⊗≫
        (Q₁ ⊗ T) ◁ l ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T' ◁ (𝟙 (P₁' ⊗ P) ⊗≫ (P₁' ⊗ P) ◁ c ⊗≫ P₁' ◁ g ▷ Q' ⊗≫ e ▷ (Q₁ ⊗ Q') ⊗≫
          𝟙 (Q₁ ⊗ Q')) ▷ T ⊗≫ (T' ⊗ (Q₁ ⊗ (Q' ⊗ T))) ◁ d ⊗≫ (T' ⊗ (Q₁ ⊗ Q')) ◁ v ▷ T' ⊗≫
        k₁ ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ Q₁ ◁ k' ▷ (T ⊗ (T ⊗ T')) ⊗≫ (Q₁ ⊗ Q') ◁ e' ▷ (T ⊗ T') ⊗≫
        Q₁ ◁ x ▷ T' ⊗≫ (Q₁ ⊗ T) ◁ l ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T' ◁ G ▷ T ⊗≫ (((T' ⊗ Q₁) ⊗ Q') ◁ (T ◁ d ⊗≫ v ▷ T') ≫
          (k₁ ▷ Q') ▷ ((T ⊗ T) ⊗ T')) ⊗≫ Q₁ ◁ k' ▷ (T ⊗ (T ⊗ T')) ⊗≫
        (Q₁ ⊗ Q') ◁ e' ▷ (T ⊗ T') ⊗≫ Q₁ ◁ x ▷ T' ⊗≫ (Q₁ ⊗ T) ◁ l ⊗≫ 𝟙 _ := by
      rw [hG]; monoidal
    _ = 𝟙 _ ⊗≫ T' ◁ G ▷ T ⊗≫ k₁ ▷ (Q' ⊗ T) ⊗≫ Q₁ ◁ ((T' ⊗ Q') ◁ (T ◁ d ⊗≫ v ▷ T') ≫
          k' ▷ ((T ⊗ T) ⊗ T')) ⊗≫ (Q₁ ⊗ Q') ◁ e' ▷ (T ⊗ T') ⊗≫ Q₁ ◁ x ▷ T' ⊗≫ (Q₁ ⊗ T) ◁ l ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 (T' ⊗ (P₁' ⊗ P)) ⊗≫ T' ◁ G ⊗≫ k₁ ▷ Q' ⊗≫ Q₁ ◁ k' ⊗≫
          𝟙 (Q₁ ⊗ (Q' ⊗ T'))) ▷ T ⊗≫ (Q₁ ⊗ (Q' ⊗ (T' ⊗ T))) ◁ d ⊗≫
        (Q₁ ⊗ (Q' ⊗ T')) ◁ v ▷ T' ⊗≫ (Q₁ ⊗ Q') ◁ e' ▷ (T ⊗ T') ⊗≫ Q₁ ◁ x ▷ T' ⊗≫
        (Q₁ ⊗ T) ◁ l ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h₈]; monoidal

/-- **A dressed coupon with bent legs**, the other way up. -/
theorem bendBottom_dressed {e : Q₁ ⊗ Q₁' ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ P' ⊗ P} {e' : T ⊗ T' ⟶ 𝟙_ C}
    {d : 𝟙_ C ⟶ T' ⊗ T} {b : T ⊗ Q ⟶ Q ⊗ T} {g : P ⊗ Q ⟶ P₁ ⊗ Q₁} {v : T ⊗ T ⟶ T ⊗ T}
    {s : Q₁ ⊗ T ⟶ T ⊗ Q₁} {x y : T ⊗ Q₁' ⟶ Q₁' ⊗ T} {l : T' ⊗ Q₁' ⟶ Q₁' ⊗ T'} {w : Q₁ ⊗ T ⟶ Q₁ ⊗ T}
    {w' : T' ⊗ Q₁' ⟶ T' ⊗ Q₁'} {k₁ : Q ⊗ T' ⟶ T' ⊗ Q} {k' : Q₁' ⊗ T' ⟶ T' ⊗ Q₁'}
    {m : P₁ ⊗ T' ⟶ T' ⊗ P₁} {m' : P' ⊗ T' ⟶ T' ⊗ P'}
    (h₁ : 𝟙 (Q₁ ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ (Q₁ ⊗ T) ◁ w' ⊗≫ Q₁ ◁ e' ▷ Q₁' ⊗≫ e ⊗≫ 𝟙 (𝟙_ C) =
      𝟙 (Q₁ ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ w ▷ (T' ⊗ Q₁') ⊗≫ Q₁ ◁ e' ▷ Q₁' ⊗≫ e ⊗≫ 𝟙 (𝟙_ C))
    (h₂ : 𝟙 (Q₁ ⊗ (T ⊗ T)) ⊗≫ Q₁ ◁ v ⊗≫ s ▷ T ⊗≫ T ◁ w ⊗≫ 𝟙 (T ⊗ (Q₁ ⊗ T)) =
      𝟙 (Q₁ ⊗ (T ⊗ T)) ⊗≫ Q₁ ◁ v ⊗≫ s ▷ T ⊗≫ 𝟙 (T ⊗ (Q₁ ⊗ T)))
    (h₃ : 𝟙 (T ⊗ (T' ⊗ Q₁')) ⊗≫ T ◁ l ⊗≫ y ▷ T' ⊗≫ Q₁' ◁ e' ⊗≫ 𝟙 Q₁' =
      𝟙 (T ⊗ (T' ⊗ Q₁')) ⊗≫ T ◁ w' ⊗≫ e' ▷ Q₁' ⊗≫ 𝟙 Q₁')
    (h₄ : 𝟙 (Q₁ ⊗ (T ⊗ Q₁')) ⊗≫ s ▷ Q₁' ⊗≫ T ◁ e ⊗≫ 𝟙 T =
      𝟙 (Q₁ ⊗ (T ⊗ Q₁')) ⊗≫ Q₁ ◁ x ⊗≫ e ▷ T ⊗≫ 𝟙 T)
    (h₅ : 𝟙 (T ⊗ (T ⊗ Q₁')) ⊗≫ v ▷ Q₁' ⊗≫ T ◁ y ⊗≫ x ▷ T ⊗≫ 𝟙 (Q₁' ⊗ (T ⊗ T)) =
      𝟙 (T ⊗ (T ⊗ Q₁')) ⊗≫ T ◁ x ⊗≫ y ▷ T ⊗≫ Q₁' ◁ v ⊗≫ 𝟙 (Q₁' ⊗ (T ⊗ T)))
    (h₆ : 𝟙 Q ⊗≫ d ▷ Q ⊗≫ T' ◁ b ⊗≫ 𝟙 (T' ⊗ (Q ⊗ T)) =
      𝟙 Q ⊗≫ Q ◁ d ⊗≫ k₁ ▷ T ⊗≫ 𝟙 (T' ⊗ (Q ⊗ T)))
    (h₇ : 𝟙 Q₁' ⊗≫ d ▷ Q₁' ⊗≫ T' ◁ y ⊗≫ 𝟙 (T' ⊗ (Q₁' ⊗ T)) =
      𝟙 Q₁' ⊗≫ Q₁' ◁ d ⊗≫ k' ▷ T ⊗≫ 𝟙 (T' ⊗ (Q₁' ⊗ T)))
    (h₈ : 𝟙 (Q ⊗ (Q₁' ⊗ T')) ⊗≫ Q ◁ k' ⊗≫ k₁ ▷ Q₁' ⊗≫ T' ◁ (bendBottom e c g) ⊗≫
        𝟙 (T' ⊗ (P' ⊗ P₁)) =
      𝟙 (Q ⊗ (Q₁' ⊗ T')) ⊗≫ (bendBottom e c g) ▷ T' ⊗≫ P' ◁ m ⊗≫ m' ▷ P₁ ⊗≫ 𝟙 (T' ⊗ (P' ⊗ P₁))) :
    bendBottom (nestedCap e' e) (nestedCup d c) (dressed b g v s) =
      𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ (bendBottom e c g ⊗ₘ bendBottom e' d v) ⊗≫ P' ◁ m ▷ T ⊗≫
        m' ▷ (P₁ ⊗ T) ⊗≫ 𝟙 _ := by
  have hG : 𝟙 (Q ⊗ Q₁') ⊗≫ c ▷ (Q ⊗ Q₁') ⊗≫ P' ◁ g ▷ Q₁' ⊗≫ (P' ⊗ P₁) ◁ e ⊗≫ 𝟙 (P' ⊗ P₁) =
      𝟙 (Q ⊗ Q₁') ⊗≫ bendBottom e c g ⊗≫ 𝟙 (P' ⊗ P₁) := by
    simp only [bendBottom]; monoidal
  generalize bendBottom e c g = G at h₈ hG ⊢
  simp only [bendBottom, dressed, tensorHom_def, nestedCup, nestedCap]
  calc
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ c ▷ (T ⊗ (Q ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫
        (T' ⊗ (P' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ P₁)) ◁ (𝟙 (Q₁ ⊗ (T ⊗ T)) ⊗≫ Q₁ ◁ v ⊗≫ s ▷ T ⊗≫
          𝟙 (T ⊗ (Q₁ ⊗ T))) ▷ (T' ⊗ Q₁') ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (T ⊗ Q₁)))) ◁ e' ▷ Q₁' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ T))) ◁ e ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ c ▷ (T ⊗ (Q ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫
        (T' ⊗ (P' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ v ▷ (T' ⊗ Q₁') ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ T))) ◁ (𝟙 (Q₁ ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ w ▷ (T' ⊗ Q₁') ⊗≫
          Q₁ ◁ e' ▷ Q₁' ⊗≫ e ⊗≫ 𝟙 (𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [← h₂]; monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ c ▷ (T ⊗ (Q ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫
        (T' ⊗ (P' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ v ▷ (T' ⊗ Q₁') ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ s ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (T ⊗ Q₁)))) ◁ (𝟙 (T ⊗ (T' ⊗ Q₁')) ⊗≫ T ◁ w' ⊗≫ e' ▷ Q₁' ⊗≫ 𝟙 Q₁') ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ T))) ◁ e ⊗≫ 𝟙 _ := by
      rw [← h₁]; monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ c ▷ (T ⊗ (Q ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫
        (T' ⊗ (P' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ v ▷ (T' ⊗ Q₁') ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ (s ▷ (T ⊗ (T' ⊗ Q₁')) ≫
          (T ⊗ Q₁) ◁ (T ◁ l ⊗≫ y ▷ T' ⊗≫ Q₁' ◁ e')) ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ T))) ◁ e ⊗≫ 𝟙 _ := by
      rw [← h₃]; monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ c ▷ (T ⊗ (Q ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫
        (T' ⊗ (P' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ v ▷ (T' ⊗ Q₁') ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (T ⊗ T))))) ◁ l ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ T)))) ◁ y ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (T ⊗ Q₁'))))) ◁ e' ⊗≫
        (T' ⊗ (P' ⊗ P₁)) ◁ (𝟙 (Q₁ ⊗ (T ⊗ Q₁')) ⊗≫ s ▷ Q₁' ⊗≫ T ◁ e ⊗≫ 𝟙 T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ c ▷ (T ⊗ (Q ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫
        (T' ⊗ (P' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ v ▷ (T' ⊗ Q₁') ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (T ⊗ T))))) ◁ l ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ T)))) ◁ y ▷ T' ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ ((T ⊗ Q₁') ◁ e' ≫
          x ▷ 𝟙_ C) ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [h₄]; monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ c ▷ (T ⊗ (Q ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫
        (T' ⊗ (P' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ (v ▷ (T' ⊗ Q₁') ≫ (T ⊗ T) ◁ l) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ T)))) ◁ y ▷ T' ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ x ▷ (T ⊗ T') ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ c ▷ (T ⊗ (Q ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫
        (T' ⊗ (P' ⊗ P)) ◁ b ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (T ⊗ T))))) ◁ l ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ (𝟙 (T ⊗ (T ⊗ Q₁')) ⊗≫ v ▷ Q₁' ⊗≫ T ◁ y ⊗≫ x ▷ T ⊗≫
          𝟙 (Q₁' ⊗ (T ⊗ T))) ▷ T' ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫
        (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ d ▷ (Q ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫ T' ◁ (c ▷ (T ⊗ Q) ≫
          (P' ⊗ P) ◁ b) ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (T ⊗ T))))) ◁ l ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ T)))) ◁ x ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ y ▷ (T ⊗ T') ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ Q₁')))) ◁ v ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [h₅]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 Q ⊗≫ d ▷ Q ⊗≫ T' ◁ b ⊗≫ 𝟙 (T' ⊗ (Q ⊗ T))) ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫
        T' ◁ c ▷ (Q ⊗ (T ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫ (T' ⊗ P') ◁ g ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (T ⊗ T))))) ◁ l ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ T)))) ◁ x ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ Q₁))) ◁ y ▷ (T ⊗ T') ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ Q₁')))) ◁ v ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ d ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ k₁ ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        T' ◁ c ▷ (Q ⊗ (T ⊗ (T ⊗ (T' ⊗ Q₁')))) ⊗≫ (T' ⊗ P') ◁ (g ▷ ((T ⊗ T) ⊗ (T' ⊗ Q₁')) ≫
          (P₁ ⊗ Q₁) ◁ ((T ⊗ T) ◁ l ⊗≫ T ◁ x ▷ T' ⊗≫ y ▷ (T ⊗ T'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ Q₁')))) ◁ v ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [h₆]; monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ d ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ k₁ ▷ (T ⊗ (T ⊗ (T' ⊗ Q₁'))) ⊗≫
        T' ◁ (c ▷ ((Q ⊗ (T ⊗ T)) ⊗ (T' ⊗ Q₁')) ≫ (P' ⊗ P) ◁ ((Q ⊗ (T ⊗ T)) ◁ l ⊗≫
            (Q ⊗ T) ◁ x ▷ T' ⊗≫ Q ◁ y ▷ (T ⊗ T'))) ⊗≫
        (T' ⊗ P') ◁ g ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ Q₁')))) ◁ v ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ d ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (k₁ ▷ ((T ⊗ T) ⊗ (T' ⊗ Q₁')) ≫
          (T' ⊗ Q) ◁ ((T ⊗ T) ◁ l ⊗≫ T ◁ x ▷ T' ⊗≫ y ▷ (T ⊗ T'))) ⊗≫
        T' ◁ c ▷ (Q ⊗ (Q₁' ⊗ (T ⊗ (T ⊗ T')))) ⊗≫ (T' ⊗ P') ◁ g ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ Q₁')))) ◁ v ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ (d ▷ (T ⊗ (T' ⊗ Q₁')) ≫ (T' ⊗ T) ◁ (T ◁ l ⊗≫ x ▷ T')) ⊗≫
        (Q ⊗ T') ◁ y ▷ (T ⊗ T') ⊗≫ k₁ ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        T' ◁ c ▷ (Q ⊗ (Q₁' ⊗ (T ⊗ (T ⊗ T')))) ⊗≫ (T' ⊗ P') ◁ g ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ Q₁')))) ◁ v ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ Q ◁ (𝟙 Q₁' ⊗≫ d ▷ Q₁' ⊗≫ T' ◁ y ⊗≫
          𝟙 (T' ⊗ (Q₁' ⊗ T))) ▷ (T ⊗ T') ⊗≫ k₁ ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        T' ◁ c ▷ (Q ⊗ (Q₁' ⊗ (T ⊗ (T ⊗ T')))) ⊗≫ (T' ⊗ P') ◁ g ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ Q₁')))) ◁ v ▷ T' ⊗≫
        (T' ⊗ (P' ⊗ (P₁ ⊗ (Q₁ ⊗ (Q₁' ⊗ T))))) ◁ e' ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ (Q ⊗ Q₁') ◁ d ▷ (T ⊗ T') ⊗≫
        Q ◁ k' ▷ (T ⊗ (T ⊗ T')) ⊗≫ k₁ ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        T' ◁ c ▷ (Q ⊗ (Q₁' ⊗ (T ⊗ (T ⊗ T')))) ⊗≫ (T' ⊗ P') ◁ (g ▷ (Q₁' ⊗ ((T ⊗ T) ⊗ T')) ≫
          (P₁ ⊗ Q₁) ◁ (Q₁' ◁ v ▷ T' ⊗≫ (Q₁' ⊗ T) ◁ e')) ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫ 𝟙 _ := by
      rw [h₇]; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ (Q ⊗ Q₁') ◁ d ▷ (T ⊗ T') ⊗≫
        Q ◁ k' ▷ (T ⊗ (T ⊗ T')) ⊗≫ k₁ ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        T' ◁ (c ▷ ((Q ⊗ Q₁') ⊗ ((T ⊗ T) ⊗ T')) ≫ (P' ⊗ P) ◁ ((Q ⊗ Q₁') ◁ v ▷ T' ⊗≫
            (Q ⊗ (Q₁' ⊗ T)) ◁ e')) ⊗≫ (T' ⊗ P') ◁ g ▷ (Q₁' ⊗ T) ⊗≫ (T' ⊗ (P' ⊗ P₁)) ◁ e ▷ T ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ (Q ⊗ Q₁') ◁ d ▷ (T ⊗ T') ⊗≫
        Q ◁ k' ▷ (T ⊗ (T ⊗ T')) ⊗≫ k₁ ▷ (Q₁' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ (T' ⊗ (Q ⊗ Q₁')) ◁ v ▷ T' ⊗≫
        (T' ⊗ (Q ⊗ (Q₁' ⊗ T))) ◁ e' ⊗≫ T' ◁ (𝟙 (Q ⊗ Q₁') ⊗≫ c ▷ (Q ⊗ Q₁') ⊗≫ P' ◁ g ▷ Q₁' ⊗≫
          (P' ⊗ P₁) ◁ e ⊗≫ 𝟙 (P' ⊗ P₁)) ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ (Q ⊗ Q₁') ◁ d ▷ (T ⊗ T') ⊗≫
        Q ◁ k' ▷ (T ⊗ (T ⊗ T')) ⊗≫ (k₁ ▷ (Q₁' ⊗ ((T ⊗ T) ⊗ T')) ≫ (T' ⊗ Q) ◁ (Q₁' ◁ v ▷ T' ⊗≫
            (Q₁' ⊗ T) ◁ e')) ⊗≫ T' ◁ G ▷ T ⊗≫ 𝟙 _ := by
      rw [hG]; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ (Q ⊗ Q₁') ◁ d ▷ (T ⊗ T') ⊗≫
        Q ◁ (k' ▷ ((T ⊗ T) ⊗ T') ≫ (T' ⊗ Q₁') ◁ (v ▷ T' ⊗≫ T ◁ e')) ⊗≫ k₁ ▷ (Q₁' ⊗ T) ⊗≫
        T' ◁ G ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ (Q ⊗ Q₁') ◁ d ▷ (T ⊗ T') ⊗≫
        (Q ⊗ (Q₁' ⊗ T')) ◁ v ▷ T' ⊗≫ (Q ⊗ (Q₁' ⊗ (T' ⊗ T))) ◁ e' ⊗≫ (𝟙 (Q ⊗ (Q₁' ⊗ T')) ⊗≫
          Q ◁ k' ⊗≫ k₁ ▷ Q₁' ⊗≫ T' ◁ G ⊗≫ 𝟙 (T' ⊗ (P' ⊗ P₁))) ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ T) ◁ l ⊗≫ Q ◁ x ▷ T' ⊗≫ ((Q ⊗ Q₁') ◁ (d ▷ (T ⊗ T') ⊗≫ T' ◁ v ▷ T' ⊗≫
            (T' ⊗ T) ◁ e') ≫ G ▷ ((T' ⊗ T) ⊗ 𝟙_ C)) ⊗≫ P' ◁ m ▷ T ⊗≫ m' ▷ (P₁ ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₈]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end FurtherTheorems.GeneralisedOrbifolds
