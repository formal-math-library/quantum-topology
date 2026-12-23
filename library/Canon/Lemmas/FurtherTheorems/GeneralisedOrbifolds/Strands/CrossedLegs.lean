/-
Dressed coupons with crossed bent legs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Linear
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Bends

/-!
# Dressed coupons with crossed bent legs

A dressed coupon of two lines with strands, whose second input and second output are bent across
each other, is a closed coupon of the strands beside a closed coupon of the lines, once the strands
are moved to the left of the lines.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.closeCrossed`: coupons with crossed bent legs.
* `FurtherTheorems.GeneralisedOrbifolds.nestedCapRight`: the turn of a line with a strand.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.closeCrossed_dressed`: dressed coupons with crossed bent legs.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P Q P₁ Q₁ Q' Q₁' T T' : C}

/-- A coupon with its second input bent up and its second output bent down; the two bent legs cross
by `x` below the coupon. -/
def closeCrossed (x : Q' ⊗ Q₁' ⟶ Q₁' ⊗ Q') (e : Q₁ ⊗ Q₁' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ Q ⊗ Q')
    (f : P ⊗ Q ⟶ P₁ ⊗ Q₁) : P ⊗ Q₁' ⟶ P₁ ⊗ Q' :=
  𝟙 _ ⊗≫ P ◁ c ▷ Q₁' ⊗≫ (P ⊗ Q) ◁ x ⊗≫ f ▷ (Q₁' ⊗ Q') ⊗≫ P₁ ◁ e ▷ Q' ⊗≫ 𝟙 _

/-- The turn down of a line with a strand on its left: that of the strand around that of the
line. -/
def nestedCapRight (e : Q₁ ⊗ Q₁' ⟶ 𝟙_ C) (d : T ⊗ T' ⟶ 𝟙_ C) :
    (Q₁ ⊗ T) ⊗ (T' ⊗ Q₁') ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ Q₁ ◁ d ▷ Q₁' ⊗≫ e

variable [BraidedCategory C] (ov : Bool)

set_option maxHeartbeats 1000000 in
/-- Two strands right and left of a line with crossed bent legs pass it. -/
theorem strands_pass {B : T ⊗ T' ⟶ T ⊗ T'} {k₁ : T' ⊗ Q₁' ⟶ Q₁' ⊗ T'} {k₂ : Q' ⊗ T' ⟶ T' ⊗ Q'}
    {a' : Q' ⊗ T ⟶ T ⊗ Q'} {b' : T ⊗ Q₁' ⟶ Q₁' ⊗ T} {cc : Q' ⊗ Q₁' ⟶ Q₁' ⊗ Q'}
    (h₁ : 𝟙 ((T ⊗ T') ⊗ Q₁') ⊗≫ B ▷ Q₁' ⊗≫ T ◁ (crossLeftwards ov Q₁' T').hom ⊗≫ b' ▷ T' =
      𝟙 _ ⊗≫ T ◁ k₁ ⊗≫ b' ▷ T' ⊗≫ Q₁' ◁ B ⊗≫ 𝟙 _)
    (h₂ : 𝟙 ((Q' ⊗ T) ⊗ T') ⊗≫ a' ▷ T' ⊗≫ T ◁ (crossLeftwards ov T' Q').hom ⊗≫ B ▷ Q' ⊗≫
        𝟙 (T ⊗ (T' ⊗ Q')) = 𝟙 _ ⊗≫ Q' ◁ B ⊗≫ a' ▷ T' ⊗≫ T ◁ k₂)
    (h₃ : 𝟙 ((Q' ⊗ T) ⊗ Q₁') ⊗≫ a' ▷ Q₁' ⊗≫ T ◁ (crossLeftwards ov Q₁' Q').hom ⊗≫ b' ▷ Q' ⊗≫
        𝟙 (Q₁' ⊗ (T ⊗ Q')) = 𝟙 _ ⊗≫ Q' ◁ b' ⊗≫ cc ▷ T ⊗≫ Q₁' ◁ a') :
    𝟙 ((Q' ⊗ T) ⊗ (T' ⊗ Q₁')) ⊗≫ a' ▷ (T' ⊗ Q₁') ⊗≫
        T ◁ (crossLeftwards ov (T' ⊗ Q₁') Q').hom ⊗≫ B ▷ (Q₁' ⊗ Q') ⊗≫
          T ◁ (crossLeftwards ov Q₁' T').hom ▷ Q' ⊗≫ b' ▷ (T' ⊗ Q') ⊗≫
            𝟙 (Q₁' ⊗ (T ⊗ (T' ⊗ Q'))) =
      𝟙 _ ⊗≫ (Q' ⊗ T) ◁ k₁ ⊗≫ Q' ◁ b' ▷ T' ⊗≫ cc ▷ (T ⊗ T') ⊗≫ (Q₁' ⊗ Q') ◁ B ⊗≫
        Q₁' ◁ a' ▷ T' ⊗≫ (Q₁' ⊗ T) ◁ k₂ ⊗≫ 𝟙 _ := by
  have hk : k₂ ▷ Q₁' ≫ (α_ T' Q' Q₁').hom ≫ T' ◁ (crossLeftwards ov Q₁' Q').hom ≫
      (α_ T' Q₁' Q').inv ≫ (crossLeftwards ov Q₁' T').hom ▷ Q' ≫ (α_ Q₁' T' Q').hom =
        (α_ Q' T' Q₁').hom ≫ Q' ◁ (crossLeftwards ov Q₁' T').hom ≫ (α_ Q' Q₁' T').inv ≫
          (crossLeftwards ov Q₁' Q').hom ▷ T' ≫ (α_ Q₁' Q' T').hom ≫ Q₁' ◁ k₂ := by
    have h : k₂ ▷ Q₁' ≫ (crossLeftwards ov Q₁' (T' ⊗ Q')).hom =
        (crossLeftwards ov Q₁' (Q' ⊗ T')).hom ≫ Q₁' ◁ k₂ := by
      cases ov
      · exact braiding_naturality_left k₂ Q₁'
      · exact braiding_inv_naturality_left k₂ Q₁'
    rw [DefectTQFT.crossLeftwards_pair, DefectTQFT.crossLeftwards_pair] at h
    simpa using h
  calc
    _ = 𝟙 _ ⊗≫ a' ▷ (T' ⊗ Q₁') ⊗≫ T ◁ (crossLeftwards ov T' Q').hom ▷ Q₁' ⊗≫
        ((T ⊗ T') ◁ (crossLeftwards ov Q₁' Q').hom ≫ B ▷ (Q₁' ⊗ Q')) ⊗≫
          T ◁ (crossLeftwards ov Q₁' T').hom ▷ Q' ⊗≫ b' ▷ (T' ⊗ Q') ⊗≫ 𝟙 _ := by
      rw [crossLeftwards_tensor (A := T') (A' := Q₁') (V := Q')]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 ((Q' ⊗ T) ⊗ T') ⊗≫ a' ▷ T' ⊗≫ T ◁ (crossLeftwards ov T' Q').hom ⊗≫ B ▷ Q' ⊗≫
          𝟙 (T ⊗ (T' ⊗ Q'))) ▷ Q₁' ⊗≫ (T ⊗ T') ◁ (crossLeftwards ov Q₁' Q').hom ⊗≫
          T ◁ (crossLeftwards ov Q₁' T').hom ▷ Q' ⊗≫ b' ▷ (T' ⊗ Q') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange B]; monoidal
    _ = 𝟙 _ ⊗≫ Q' ◁ B ▷ Q₁' ⊗≫ a' ▷ (T' ⊗ Q₁') ⊗≫
        T ◁ (k₂ ▷ Q₁' ≫ (α_ T' Q' Q₁').hom ≫ T' ◁ (crossLeftwards ov Q₁' Q').hom ≫
          (α_ T' Q₁' Q').inv ≫ (crossLeftwards ov Q₁' T').hom ▷ Q' ≫ (α_ Q₁' T' Q').hom) ⊗≫
            b' ▷ (T' ⊗ Q') ⊗≫ 𝟙 _ := by rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ Q' ◁ B ▷ Q₁' ⊗≫ (a' ▷ (T' ⊗ Q₁') ≫
          (T ⊗ Q') ◁ (crossLeftwards ov Q₁' T').hom) ⊗≫
        T ◁ (crossLeftwards ov Q₁' Q').hom ▷ T' ⊗≫ ((T ⊗ Q₁') ◁ k₂ ≫ b' ▷ (T' ⊗ Q')) ⊗≫
          𝟙 _ := by rw [hk]; monoidal
    _ = 𝟙 _ ⊗≫ Q' ◁ B ▷ Q₁' ⊗≫ (Q' ⊗ T) ◁ (crossLeftwards ov Q₁' T').hom ⊗≫
        (𝟙 ((Q' ⊗ T) ⊗ Q₁') ⊗≫ a' ▷ Q₁' ⊗≫ T ◁ (crossLeftwards ov Q₁' Q').hom ⊗≫ b' ▷ Q' ⊗≫
          𝟙 (Q₁' ⊗ (T ⊗ Q'))) ▷ T' ⊗≫ (Q₁' ⊗ T) ◁ k₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange a', whisker_exchange b']; monoidal
    _ = 𝟙 _ ⊗≫ Q' ◁ (𝟙 ((T ⊗ T') ⊗ Q₁') ⊗≫ B ▷ Q₁' ⊗≫ T ◁ (crossLeftwards ov Q₁' T').hom ⊗≫
          b' ▷ T') ⊗≫ cc ▷ (T ⊗ T') ⊗≫ Q₁' ◁ a' ▷ T' ⊗≫ (Q₁' ⊗ T) ◁ k₂ ⊗≫ 𝟙 _ := by
      rw [h₃]; monoidal
    _ = 𝟙 _ ⊗≫ (Q' ⊗ T) ◁ k₁ ⊗≫ Q' ◁ b' ▷ T' ⊗≫ ((Q' ⊗ Q₁') ◁ B ≫ cc ▷ (T ⊗ T')) ⊗≫
        Q₁' ◁ a' ▷ T' ⊗≫ (Q₁' ⊗ T) ◁ k₂ ⊗≫ 𝟙 _ := by rw [h₁]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

set_option maxHeartbeats 1000000 in
/-- **A dressed coupon with crossed bent legs**: the strands meet in a closed coupon on the left of
a closed coupon of the lines. -/
theorem closeCrossed_dressed {cX : 𝟙_ C ⟶ Q ⊗ Q'} {eX : Q₁ ⊗ Q₁' ⟶ 𝟙_ C}
    {cT : 𝟙_ C ⟶ T ⊗ T'} {eT : T ⊗ T' ⟶ 𝟙_ C} {a : T ⊗ Q ⟶ Q ⊗ T} {b : Q₁ ⊗ T ⟶ T ⊗ Q₁}
    {g : P ⊗ Q ⟶ P₁ ⊗ Q₁} {v : T ⊗ T ⟶ T ⊗ T} {B : T ⊗ T' ⟶ T ⊗ T'}
    {k₁ : T' ⊗ Q₁' ⟶ Q₁' ⊗ T'} {k₂ : Q' ⊗ T' ⟶ T' ⊗ Q'} {a' : Q' ⊗ T ⟶ T ⊗ Q'}
    {b' : T ⊗ Q₁' ⟶ Q₁' ⊗ T} {cc : Q' ⊗ Q₁' ⟶ Q₁' ⊗ Q'}
    (hB : closeCrossed (crossLeftwards ov T' T').hom eT cT v = B)
    (hcup : T ◁ cX ⊗≫ a ▷ Q' ⊗≫ 𝟙 (Q ⊗ (T ⊗ Q')) = 𝟙 _ ⊗≫ cX ▷ T ⊗≫ Q ◁ a')
    (hcap : 𝟙 ((Q₁ ⊗ T) ⊗ Q₁') ⊗≫ b ▷ Q₁' ⊗≫ T ◁ eX = 𝟙 _ ⊗≫ Q₁ ◁ b' ⊗≫ eX ▷ T ⊗≫ 𝟙 _)
    (h₁ : 𝟙 ((T ⊗ T') ⊗ Q₁') ⊗≫ B ▷ Q₁' ⊗≫ T ◁ (crossLeftwards ov Q₁' T').hom ⊗≫ b' ▷ T' =
      𝟙 _ ⊗≫ T ◁ k₁ ⊗≫ b' ▷ T' ⊗≫ Q₁' ◁ B ⊗≫ 𝟙 _)
    (h₂ : 𝟙 ((Q' ⊗ T) ⊗ T') ⊗≫ a' ▷ T' ⊗≫ T ◁ (crossLeftwards ov T' Q').hom ⊗≫ B ▷ Q' ⊗≫
        𝟙 (T ⊗ (T' ⊗ Q')) = 𝟙 _ ⊗≫ Q' ◁ B ⊗≫ a' ▷ T' ⊗≫ T ◁ k₂)
    (h₃ : 𝟙 ((Q' ⊗ T) ⊗ Q₁') ⊗≫ a' ▷ Q₁' ⊗≫ T ◁ (crossLeftwards ov Q₁' Q').hom ⊗≫ b' ▷ Q' ⊗≫
        𝟙 (Q₁' ⊗ (T ⊗ Q')) = 𝟙 _ ⊗≫ Q' ◁ b' ⊗≫ cc ▷ T ⊗≫ Q₁' ◁ a') :
    closeCrossed (crossLeftwards ov (T' ⊗ Q₁') (T' ⊗ Q')).hom (nestedCapRight eX eT)
        (nestedCup cX cT) (dressed a g v b) =
      𝟙 _ ⊗≫ (P ⊗ T) ◁ k₁ ⊗≫ P ◁ b' ▷ T' ⊗≫ (closeCrossed cc eX cX g ⊗ₘ B) ⊗≫
        P₁ ◁ a' ▷ T' ⊗≫ (P₁ ⊗ T) ◁ k₂ ⊗≫ 𝟙 _ := by
  have e₀ : (crossLeftwards ov (T' ⊗ Q₁') (T' ⊗ Q')).hom = 𝟙 _ ⊗≫
      T' ◁ (crossLeftwards ov (T' ⊗ Q₁') Q').hom ⊗≫
      (crossLeftwards ov T' T').hom ▷ (Q₁' ⊗ Q') ⊗≫ T' ◁ (crossLeftwards ov Q₁' T').hom ▷ Q' ⊗≫
        𝟙 _ := by
    rw [DefectTQFT.crossLeftwards_pair, crossLeftwards_tensor (A := T') (A' := Q₁') (V := T')]
    monoidal
  -- the two lines right of the strand `Q'` and the inputs
  let R : Q' ⊗ (T' ⊗ Q₁') ⟶ T ⊗ (T' ⊗ (Q₁' ⊗ (T' ⊗ Q'))) :=
    𝟙 _ ⊗≫ cT ▷ (Q' ⊗ (T' ⊗ Q₁')) ⊗≫ (T ⊗ T') ◁ (crossLeftwards ov (T' ⊗ Q₁') Q').hom ⊗≫
      T ◁ (crossLeftwards ov T' T').hom ▷ (Q₁' ⊗ Q') ⊗≫
      (T ⊗ T') ◁ (crossLeftwards ov Q₁' T').hom ▷ Q' ⊗≫ 𝟙 _
  have hR : T ◁ R ⊗≫ v ▷ (T' ⊗ (Q₁' ⊗ (T' ⊗ Q'))) ⊗≫ T ◁ eT ▷ (Q₁' ⊗ (T' ⊗ Q')) ⊗≫
      𝟙 (T ⊗ (Q₁' ⊗ (T' ⊗ Q'))) = 𝟙 _ ⊗≫ T ◁ (crossLeftwards ov (T' ⊗ Q₁') Q').hom ⊗≫
        B ▷ (Q₁' ⊗ Q') ⊗≫ T ◁ (crossLeftwards ov Q₁' T').hom ▷ Q' ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ T ◁ (cT ▷ (Q' ⊗ (T' ⊗ Q₁')) ≫
            (T ⊗ T') ◁ (crossLeftwards ov (T' ⊗ Q₁') Q').hom) ⊗≫
          (T ⊗ T) ◁ (crossLeftwards ov T' T').hom ▷ (Q₁' ⊗ Q') ⊗≫
          ((T ⊗ T) ◁ (T' ◁ (crossLeftwards ov Q₁' T').hom ▷ Q') ≫
            v ▷ (T' ⊗ ((Q₁' ⊗ T') ⊗ Q'))) ⊗≫ T ◁ eT ▷ (Q₁' ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
        simp only [R]; monoidal
      _ = 𝟙 _ ⊗≫ T ◁ (crossLeftwards ov (T' ⊗ Q₁') Q').hom ⊗≫ T ◁ cT ▷ (T' ⊗ (Q₁' ⊗ Q')) ⊗≫
          (T ⊗ T) ◁ (crossLeftwards ov T' T').hom ▷ (Q₁' ⊗ Q') ⊗≫
          v ▷ (T' ⊗ (T' ⊗ (Q₁' ⊗ Q'))) ⊗≫
          T ◁ ((T ⊗ T') ◁ ((crossLeftwards ov Q₁' T').hom ▷ Q') ≫
            eT ▷ ((Q₁' ⊗ T') ⊗ Q')) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange cT, whisker_exchange v]; monoidal
      _ = _ := by
        rw [whisker_exchange eT, ← hB]; simp only [closeCrossed]; monoidal
  have hS := strands_pass ov h₁ h₂ h₃
  let W : T ⊗ (Q' ⊗ (T' ⊗ Q₁')) ⟶ Q₁' ⊗ (T ⊗ (T' ⊗ Q')) :=
    T ◁ (crossLeftwards ov (T' ⊗ Q₁') Q').hom ⊗≫ B ▷ (Q₁' ⊗ Q') ⊗≫
      T ◁ (crossLeftwards ov Q₁' T').hom ▷ Q' ⊗≫ b' ▷ (T' ⊗ Q') ⊗≫ 𝟙 _
  let K₁ : T ⊗ (T' ⊗ Q₁') ⟶ Q₁' ⊗ (T ⊗ T') := T ◁ k₁ ⊗≫ b' ▷ T' ⊗≫ 𝟙 _
  let K₂ : Q' ⊗ (T ⊗ T') ⟶ T ⊗ (T' ⊗ Q') := 𝟙 _ ⊗≫ a' ▷ T' ⊗≫ T ◁ k₂
  let H₀ : (P ⊗ Q) ⊗ Q₁' ⟶ P₁ := g ▷ Q₁' ⊗≫ P₁ ◁ eX ⊗≫ 𝟙 _
  let H : (P ⊗ Q) ⊗ (Q₁' ⊗ Q') ⟶ P₁ ⊗ Q' := g ▷ (Q₁' ⊗ Q') ⊗≫ P₁ ◁ eX ▷ Q' ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (P ⊗ T) ◁ cX ▷ (T' ⊗ Q₁') ⊗≫
        P ◁ ((T ⊗ Q) ◁ R ≫ a ▷ (T ⊗ (T' ⊗ (Q₁' ⊗ (T' ⊗ Q'))))) ⊗≫
        g ▷ (T ⊗ (T ⊗ (T' ⊗ (Q₁' ⊗ (T' ⊗ Q'))))) ⊗≫
        (P₁ ⊗ Q₁) ◁ v ▷ (T' ⊗ (Q₁' ⊗ (T' ⊗ Q'))) ⊗≫
        P₁ ◁ (b ▷ ((T ⊗ T') ⊗ (Q₁' ⊗ (T' ⊗ Q'))) ≫ (T ⊗ Q₁) ◁ (eT ▷ (Q₁' ⊗ (T' ⊗ Q')))) ⊗≫
        (P₁ ⊗ T) ◁ eX ▷ (T' ⊗ Q') ⊗≫ 𝟙 _ := by
      rw [closeCrossed, e₀]
      simp only [dressed, nestedCup, nestedCapRight, tensorHom_def, R]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ T) ◁ cX ▷ (T' ⊗ Q₁') ⊗≫ P ◁ a ▷ (Q' ⊗ (T' ⊗ Q₁')) ⊗≫
        ((P ⊗ Q) ◁ (T ◁ R) ≫ g ▷ (T ⊗ (T ⊗ (T' ⊗ (Q₁' ⊗ (T' ⊗ Q')))))) ⊗≫
        (P₁ ⊗ Q₁) ◁ v ▷ (T' ⊗ (Q₁' ⊗ (T' ⊗ Q'))) ⊗≫
        (P₁ ⊗ (Q₁ ⊗ T)) ◁ eT ▷ (Q₁' ⊗ (T' ⊗ Q')) ⊗≫
        P₁ ◁ (𝟙 ((Q₁ ⊗ T) ⊗ Q₁') ⊗≫ b ▷ Q₁' ⊗≫ T ◁ eX) ▷ (T' ⊗ Q') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange a, ← whisker_exchange b]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (T ◁ cX ⊗≫ a ▷ Q' ⊗≫ 𝟙 (Q ⊗ (T ⊗ Q'))) ▷ (T' ⊗ Q₁') ⊗≫
        g ▷ (T ⊗ (Q' ⊗ (T' ⊗ Q₁'))) ⊗≫
        (P₁ ⊗ Q₁) ◁ (T ◁ R ⊗≫ v ▷ (T' ⊗ (Q₁' ⊗ (T' ⊗ Q'))) ⊗≫ T ◁ eT ▷ (Q₁' ⊗ (T' ⊗ Q')) ⊗≫
          𝟙 (T ⊗ (Q₁' ⊗ (T' ⊗ Q')))) ⊗≫ (P₁ ⊗ Q₁) ◁ b' ▷ (T' ⊗ Q') ⊗≫
        P₁ ◁ eX ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange g, hcap]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ cX ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫ (P ⊗ Q) ◁ a' ▷ (T' ⊗ Q₁') ⊗≫
        (g ▷ (T ⊗ (Q' ⊗ (T' ⊗ Q₁'))) ≫ (P₁ ⊗ Q₁) ◁ W) ⊗≫ P₁ ◁ eX ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
          𝟙 _ := by
      rw [hR, hcup]; simp only [W]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ cX ▷ (T ⊗ (T' ⊗ Q₁')) ⊗≫
        (P ⊗ Q) ◁ (𝟙 ((Q' ⊗ T) ⊗ (T' ⊗ Q₁')) ⊗≫ a' ▷ (T' ⊗ Q₁') ⊗≫
          T ◁ (crossLeftwards ov (T' ⊗ Q₁') Q').hom ⊗≫ B ▷ (Q₁' ⊗ Q') ⊗≫
            T ◁ (crossLeftwards ov Q₁' T').hom ▷ Q' ⊗≫ b' ▷ (T' ⊗ Q') ⊗≫
              𝟙 (Q₁' ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ H₀ ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange g]; simp only [W, H₀]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (cX ▷ (T ⊗ (T' ⊗ Q₁')) ≫ (Q ⊗ Q') ◁ K₁) ⊗≫
        (P ⊗ Q) ◁ cc ▷ (T ⊗ T') ⊗≫ ((P ⊗ Q) ⊗ (Q₁' ⊗ Q')) ◁ B ⊗≫
          (((P ⊗ Q) ⊗ Q₁') ◁ K₂ ≫ H₀ ▷ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [hS]; simp only [K₁, K₂]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ K₁ ⊗≫ P ◁ cX ▷ (Q₁' ⊗ (T ⊗ T')) ⊗≫
        (P ⊗ Q) ◁ cc ▷ (T ⊗ T') ⊗≫ (((P ⊗ Q) ⊗ (Q₁' ⊗ Q')) ◁ B ≫ H ▷ (T ⊗ T')) ⊗≫
          P₁ ◁ K₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange cX, whisker_exchange H₀]; simp only [H₀, H]; monoidal
    _ = _ := by
      rw [whisker_exchange H, tensorHom_def]; simp only [K₁, K₂, H, closeCrossed]; monoidal

end FurtherTheorems.GeneralisedOrbifolds
