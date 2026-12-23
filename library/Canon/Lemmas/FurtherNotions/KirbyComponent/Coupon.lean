/-
Coupons that take in a strand from the right edge.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.Curl

/-!
# Moving a coupon along a strand

A coupon `X ⊗ Z ⟶ Y` on a strand takes in `Z`, which comes from the right edge past the strands in
between.  It moves past other pieces of a diagram and past crossings of its own strand.  At a
maximum it moves to the other end, where it becomes a coupon `Y ⊗ Z ⟶ X`.

## Main definitions

* `FurtherNotions.KirbyComponent.onLast`, `passStrand`: a coupon on the last strand, and one more strand
  to the right of a coupon.
* `FurtherNotions.KirbyComponent.IsMate`, `mate`: the coupons on the two ends of a maximum.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyComponent

section Pass

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A coupon that takes in `Z` from the right edge, one more strand standing in between. -/
def passStrand {P Q Z R : C} (h : Q ⊗ Z ⟶ Z ⊗ Q) (f : P ⊗ Z ⟶ R) : (P ⊗ Q) ⊗ Z ⟶ R ⊗ Q :=
  (α_ P Q Z).hom ≫ P ◁ h ≫ (α_ P Z Q).inv ≫ f ▷ Q

/-- A coupon on the last strand, with further strands on its left. -/
def onLast (W : C) {X Z Y : C} (J : X ⊗ Z ⟶ Y) : (W ⊗ X) ⊗ Z ⟶ W ⊗ Y :=
  (α_ W X Z).hom ≫ W ◁ J

/-- A morphism on the left of a coupon on the last strand may come before or after it. -/
theorem onLast_comp_whiskerRight {W W' X Z Y : C} (J : X ⊗ Z ⟶ Y) (f : W ⟶ W') :
    onLast W J ≫ f ▷ Y = (f ▷ X) ▷ Z ≫ onLast W' J := by
  simp only [onLast, Category.assoc]
  rw [whisker_exchange, whiskerRight_tensor_assoc]
  simp

/-- A morphism behind the coupon and one on its left are a tensor product behind the coupon. -/
theorem onLast_comp_tensorHom {X X' P S R Z : C} (f : X ⟶ X') (j : P ⊗ Z ⟶ S) (g : S ⟶ R) :
    (f ▷ P) ▷ Z ≫ onLast X' (j ≫ g) = onLast X j ≫ (f ⊗ₘ g) := by
  rw [tensorHom_def, ← Category.assoc, onLast_comp_whiskerRight, Category.assoc]
  simp [onLast]

/-- A morphism in front of the coupon and one on its left are a tensor product in front of it. -/
theorem tensorHom_comp_onLast {X X' P S R Z : C} (f : X ⟶ X') (g : P ⟶ S) (j : S ⊗ Z ⟶ R) :
    (f ▷ P) ▷ Z ≫ onLast X' (g ▷ Z ≫ j) = (f ⊗ₘ g) ▷ Z ≫ onLast X' j := by
  rw [tensorHom_def, comp_whiskerRight, Category.assoc]
  simp [onLast]

/-- With nothing on its left the coupon on the last strand is the coupon itself. -/
theorem onLast_unit {X Y Z : C} (J : X ⊗ Z ⟶ Y) :
    onLast (𝟙_ C) J = (λ_ X).hom ▷ Z ≫ J ≫ (λ_ Y).inv := by
  simp only [onLast]
  monoidal

/-- Two bundles on the left of a coupon may be put there one after the other. -/
theorem onLast_tensor {W W' X Y Z : C} (J : X ⊗ Z ⟶ Y) :
    onLast W (onLast W' J) = (α_ W W' X).inv ▷ Z ≫ onLast (W ⊗ W') J ≫ (α_ W W' Y).hom := by
  simp only [onLast]
  monoidal

/-- A bundle on the left and a strand on the right of a coupon may be put there in either order. -/
theorem onLast_passStrand {W Q X Y Z : C} (h : Q ⊗ Z ⟶ Z ⊗ Q) (J : X ⊗ Z ⟶ Y) :
    onLast W (passStrand h J) =
      (α_ W X Q).inv ▷ Z ≫ passStrand h (onLast W J) ≫ (α_ W Y Q).hom := by
  simp only [onLast, passStrand]
  monoidal

/-- A morphism behind the coupon stays behind it when a strand is put on the right. -/
theorem passStrand_comp {P Q Z R S : C} (h : Q ⊗ Z ⟶ Z ⊗ Q) (f : P ⊗ Z ⟶ R) (s : R ⟶ S) :
    passStrand h (f ≫ s) = passStrand h f ≫ s ▷ Q := by
  simp [passStrand]

/-- A morphism in front of the coupon stays in front of it when a strand is put on the right. -/
theorem whiskerRight_comp_passStrand {P P' Q Z R : C} (h : Q ⊗ Z ⟶ Z ⊗ Q) (s : P ⟶ P')
    (f : P' ⊗ Z ⟶ R) : (s ▷ Q) ▷ Z ≫ passStrand h f = passStrand h (s ▷ Z ≫ f) :=
  calc _ = (α_ P Q Z).hom ≫ (s ▷ (Q ⊗ Z) ≫ P' ◁ h) ≫ (α_ P' Z Q).inv ≫ f ▷ Q := by
        simp only [passStrand]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [passStrand]
        monoidal

variable [BraidedCategory C]

/-- A morphism of the strands on the right of a coupon may come before or after it. -/
theorem passStrand_natural {P Q Q' Z R : C} (f : P ⊗ Z ⟶ R) (g : Q ⟶ Q') :
    passStrand (β_ Q Z).hom f ≫ R ◁ g = (P ◁ g) ▷ Z ≫ passStrand (β_ Q' Z).hom f := by
  simp only [passStrand, Category.assoc]
  rw [← whisker_exchange]
  have h := BraidedCategory.braiding_naturality_left g Z
  calc _ = (α_ P Q Z).hom ≫ P ◁ ((β_ Q Z).hom ≫ Z ◁ g) ≫ (α_ P Z Q').inv ≫ f ▷ Q' := by monoidal
    _ = _ := by
        rw [← h]
        monoidal

/-- Two bundles on the right of a coupon may be put there one after the other. -/
theorem passStrand_tensor {P D E Z R : C} (f : P ⊗ Z ⟶ R) :
    passStrand (β_ E Z).hom (passStrand (β_ D Z).hom f) =
      (α_ P D E).hom ▷ Z ≫ passStrand (β_ (D ⊗ E) Z).hom f ≫ (α_ R D E).inv := by
  simp only [passStrand, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- With nothing on its right the coupon is the coupon itself. -/
theorem passStrand_unit {P Z R : C} (f : P ⊗ Z ⟶ R) :
    passStrand (β_ (𝟙_ C) Z).hom f = (ρ_ P).hom ▷ Z ≫ f ≫ (ρ_ R).inv := by
  simp only [passStrand, braiding_tensorUnit_left]
  monoidal

/-- Strands that cross over a coupon from the left stand on its right afterwards. -/
theorem onLast_comp_braiding {D X Y Z : C} (J : X ⊗ Z ⟶ Y) :
    onLast D J ≫ (β_ D Y).hom = (β_ D X).hom ▷ Z ≫ passStrand (β_ D Z).hom J := by
  rw [onLast, Category.assoc, BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_tensor_right_hom]
  simp [passStrand]

/-- Strands that cross a coupon from the right stand on its left afterwards. -/
theorem passStrand_comp_braiding {E X Y Z : C} (J : X ⊗ Z ⟶ Y) :
    passStrand (β_ Z E).inv J ≫ (β_ Y E).hom = (β_ X E).hom ▷ Z ≫ onLast E J := by
  simp only [passStrand, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
  simp [onLast]

/-- A morphism behind the coupon and one on its right are a tensor product behind the coupon. -/
theorem passStrand_comp_tensorHom {P S R Q Q' Z : C} (j : P ⊗ Z ⟶ S) (f : S ⟶ R) (g : Q ⟶ Q') :
    passStrand (β_ Q Z).hom (j ≫ f) ≫ R ◁ g = passStrand (β_ Q Z).hom j ≫ (f ⊗ₘ g) := by
  rw [passStrand_comp, tensorHom_def, Category.assoc]

/-- A morphism in front of the coupon and one on its right are a tensor product in front of it. -/
theorem tensorHom_comp_passStrand {P S R Q Q' Z : C} (f : P ⟶ S) (j : S ⊗ Z ⟶ R) (g : Q ⟶ Q') :
    passStrand (β_ Q Z).hom (f ▷ Z ≫ j) ≫ R ◁ g =
      (f ⊗ₘ g) ▷ Z ≫ passStrand (β_ Q' Z).hom j := by
  rw [passStrand_natural, ← whiskerRight_comp_passStrand, tensorHom_def', comp_whiskerRight,
    Category.assoc]

end Pass

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X Y Z : C}
  [ExactPairing X X] [ExactPairing Y Y]

/-- Two coupons which become equal under a maximum: on its right end, from `X` to `Y`, and on its
left end, from `Y` to `X`. -/
def IsMate (J : X ⊗ Z ⟶ Y) (J' : Y ⊗ Z ⟶ X) : Prop :=
  onLast Y J ≫ ε_ Y Y = passStrand (β_ X Z).hom J' ≫ ε_ X X

/-- The coupon on the other end of a maximum. -/
def mate (J : X ⊗ Z ⟶ Y) : Y ⊗ Z ⟶ X :=
  (ρ_ (Y ⊗ Z)).inv ≫ (Y ⊗ Z) ◁ η_ X X ≫ (α_ (Y ⊗ Z) X X).inv ≫
    ((α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫ Y ◁ J ≫ ε_ Y Y) ▷ X ≫ (λ_ X).hom

/-- Under a maximum a coupon is equal to its mate on the other end. -/
theorem isMate_mate (J : X ⊗ Z ⟶ Y) : IsMate J (mate J) := by
  refine Eq.symm ?_
  calc _ = 𝟙 _ ⊗≫ Y ◁ (β_ X Z).hom ⊗≫ (Y ⊗ Z) ◁ η_ X X ▷ X ⊗≫ Y ◁ (β_ X Z).inv ▷ X ▷ X ⊗≫
        ((Y ◁ J ≫ ε_ Y Y) ▷ (X ⊗ X) ≫ 𝟙_ C ◁ ε_ X X) ⊗≫ 𝟙 _ := by
        simp only [mate, passStrand]
        monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ X Z).hom ⊗≫ (Y ⊗ Z) ◁ η_ X X ▷ X ⊗≫
        Y ◁ ((β_ X Z).inv ▷ (X ⊗ X) ≫ (X ⊗ Z) ◁ ε_ X X) ⊗≫ Y ◁ J ⊗≫ ε_ Y Y := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ X Z).hom ⊗≫ (Y ⊗ Z) ◁ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ⊗≫
        Y ◁ (β_ X Z).inv ⊗≫ Y ◁ J ⊗≫ ε_ Y Y := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ ((β_ X Z).hom ≫ (β_ X Z).inv) ⊗≫ Y ◁ J ⊗≫ ε_ Y Y := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        simp only [onLast]
        monoidal

/-- A coupon on the left end of a maximum is its mate on the right end. -/
theorem IsMate.whiskerRight_comp_evaluation {J : X ⊗ Z ⟶ Y} {J' : Y ⊗ Z ⟶ X} (h : IsMate J J') :
    J' ▷ X ≫ ε_ X X = (α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫ Y ◁ J ≫ ε_ Y Y := by
  rw [IsMate, onLast, passStrand] at h
  simp only [Category.assoc, cancel_epi] at h
  rw [h, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
  simp

/-- The mate respects endomorphisms of the bundle `Z` that comes from the right edge. -/
theorem mate_whiskerLeft_comp (e : Z ⟶ Z) (J : X ⊗ Z ⟶ Y) :
    mate (X ◁ e ≫ J) = Y ◁ e ≫ mate J := by
  simp only [mate]
  calc _ = 𝟙 _ ⊗≫ (Y ⊗ Z) ◁ η_ X X ⊗≫ Y ◁ ((β_ X Z).inv ≫ X ◁ e) ▷ X ⊗≫
        (Y ◁ J ≫ ε_ Y Y) ▷ X ⊗≫ 𝟙 X := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (Z ◁ η_ X X ≫ e ▷ (X ⊗ X)) ⊗≫ Y ◁ (β_ X Z).inv ▷ X ⊗≫
        (Y ◁ J ≫ ε_ Y Y) ▷ X ⊗≫ 𝟙 X := by
        rw [← BraidedCategory.braiding_inv_naturality_left]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- Mates are also equal above a minimum. -/
theorem IsMate.coevaluation {J : X ⊗ Z ⟶ Y} {J' : Y ⊗ Z ⟶ X} (h : IsMate J J') :
    η_ Y Y ▷ Z ≫ onLast Y J' = η_ X X ▷ Z ≫ passStrand (β_ X Z).hom J := by
  have hη : η_ X X ▷ Z ≫ (α_ X X Z).hom ≫ X ◁ (β_ X Z).hom =
      (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ η_ X X ≫ (α_ Z X X).inv ≫ (β_ X Z).inv ▷ X ≫
        (α_ X Z X).hom := by
    have e := BraidedCategory.braiding_naturality_left (η_ X X) Z
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at e
    rw [← cancel_mono ((α_ X Z X).inv ≫ (β_ X Z).hom ▷ X ≫ (α_ Z X X).hom)]
    simpa using e
  rw [onLast, passStrand, reassoc_of% hη]
  calc _ = 𝟙 _ ⊗≫ η_ Y Y ▷ Z ⊗≫ Y ◁ J' ⊗≫ Y ◁ (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
    _ = 𝟙 _ ⊗≫ η_ Y Y ▷ Z ⊗≫ Y ◁ (J' ▷ 𝟙_ C ≫ X ◁ η_ X X) ⊗≫ Y ◁ ε_ X X ▷ X ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ Y Y ▷ Z ⊗≫ Y ◁ (Y ⊗ Z) ◁ η_ X X ⊗≫ Y ◁ (J' ▷ X ≫ ε_ X X) ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y Y ▷ (Z ⊗ 𝟙_ C) ≫ (Y ⊗ Y) ◁ (Z ◁ η_ X X ⊗≫ (β_ X Z).inv ▷ X ⊗≫ J ▷ X)) ⊗≫
        Y ◁ ε_ Y Y ▷ X ⊗≫ 𝟙 _ := by
        rw [h.whiskerRight_comp_evaluation]
        monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ η_ X X ⊗≫ (β_ X Z).inv ▷ X ⊗≫ J ▷ X ⊗≫
        (η_ Y Y ▷ Y ⊗≫ Y ◁ ε_ Y Y) ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

/-- The coupon turned once more, around a maximum of `X`, is the first coupon: its source and
target strand are curled alike and the third strand is free. -/
theorem IsMate.symm {J : X ⊗ Z ⟶ Y} {J' : Y ⊗ Z ⟶ X} (h : IsMate J J') (tX : X ⟶ X) (tY : Y ⟶ Y)
    (hX : (β_ X X).hom ≫ X ◁ tX ≫ ε_ X X = ε_ X X)
    (hY : (β_ Y Y).hom ≫ Y ◁ tY ≫ ε_ Y Y = ε_ Y Y) (hJ : tX ▷ Z ≫ J = J ≫ tY)
    (hZ : passStrand (β_ Y Z).hom J = passStrand (β_ Z Y).inv J) : IsMate J' J := by
  have e₁ : X ◁ J' ≫ ε_ X X =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (J ≫ tY) ≫ ε_ Y Y :=
    calc _ = X ◁ J' ≫ (β_ X X).hom ≫ X ◁ tX ≫ ε_ X X := by rw [hX]
      _ = (β_ X (Y ⊗ Z)).hom ≫ (J' ▷ X ≫ X ◁ tX) ≫ ε_ X X := by
          rw [BraidedCategory.braiding_naturality_right_assoc]
          simp
      _ = (β_ X (Y ⊗ Z)).hom ≫ (Y ⊗ Z) ◁ tX ≫ (α_ Y Z X).hom ≫ Y ◁ (β_ X Z).inv ≫ Y ◁ J ≫
            ε_ Y Y := by
          rw [← whisker_exchange, Category.assoc, h.whiskerRight_comp_evaluation]
      _ = (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
            Y ◁ ((β_ X Z).hom ≫ Z ◁ tX ≫ (β_ X Z).inv) ≫ Y ◁ J ≫ ε_ Y Y := by
          rw [BraidedCategory.braiding_tensor_right_hom]
          monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id,
            ← MonoidalCategory.whiskerLeft_comp_assoc, hJ]
  have e₂ : passStrand (β_ Y Z).hom J ≫ ε_ Y Y =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (J ≫ tY) ≫ ε_ Y Y :=
    calc _ = (α_ X Y Z).hom ≫ X ◁ (β_ Z Y).inv ≫ (α_ X Z Y).inv ≫
            (J ▷ Y ≫ (β_ Y Y).hom) ≫ Y ◁ tY ≫ ε_ Y Y := by
          rw [hZ, passStrand]
          simp only [Category.assoc]
          rw [hY]
      _ = (α_ X Y Z).hom ≫ X ◁ ((β_ Z Y).inv ≫ (β_ Z Y).hom) ≫ (α_ X Y Z).inv ≫
            (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ J ≫ Y ◁ tY ≫ ε_ Y Y := by
          rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
          monoidal
      _ = _ := by
          rw [Iso.inv_hom_id]
          simp
  rw [IsMate, onLast, Category.assoc, e₁, e₂]
  simp

end Mate

end FurtherNotions.KirbyComponent
