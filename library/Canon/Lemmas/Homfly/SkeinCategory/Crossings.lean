/-
All crossings of two points of either sign are admissible.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Admissible
import Canon.Lemmas.Pivotal.Curl
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# All crossings of two signed points are admissible

A crossing with a dual strand is the crossing with the strand, turned by a cup and a cap.  Hence,
when the cups and caps of `X` and `X'` are those of two exact pairings whose left and right curls
of `X` are the same invertible scalar and the loop is a scalar, all eight crossings of the two
objects are admissible.

* `Homfly.inv_braiding_eq_turn`, `Homfly.braiding_eq_turn`: the turned crossings.
* `Homfly.SkeinData`: the hypotheses on `X` and `X'`.
* `Homfly.SkeinData.isAdmissible_crossings`: the conclusion.
-/

open CategoryTheory MonoidalCategory BraidRep

universe w v u

namespace Homfly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `A ⊗ L ⟶ L ⊗ A` turned by a pairing of `L` with `R`. -/
def turn (A L R : C) [ExactPairing L R] (m : A ⊗ L ⟶ L ⊗ A) : R ⊗ A ⟶ A ⊗ R :=
  (ρ_ (R ⊗ A)).inv ≫ (R ⊗ A) ◁ η_ L R ≫ (α_ R A (L ⊗ R)).hom ≫
    R ◁ ((α_ A L R).inv ≫ m ▷ R ≫ (α_ L A R).hom) ≫ (α_ R L (A ⊗ R)).inv ≫
      ε_ L R ▷ (A ⊗ R) ≫ (λ_ (A ⊗ R)).hom

/-- A turned morphism that passes the coevaluation as `g` is `g`. -/
theorem turn_eq_of_coevaluation (A L R : C) [ExactPairing L R] (m : A ⊗ L ⟶ L ⊗ A)
    (g : R ⊗ A ⟶ A ⊗ R)
    (h : A ◁ η_ L R ≫ (α_ A L R).inv ≫ m ▷ R ≫ (α_ L A R).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ η_ L R ▷ A ≫ (α_ L R A).hom ≫ L ◁ g) :
    turn A L R m = g := by
  calc turn A L R m = (ρ_ (R ⊗ A)).inv ≫ (α_ R A (𝟙_ C)).hom ≫
        R ◁ (A ◁ η_ L R ≫ (α_ A L R).inv ≫ m ▷ R ≫ (α_ L A R).hom) ≫
          (α_ R L (A ⊗ R)).inv ≫ ε_ L R ▷ (A ⊗ R) ≫ (λ_ (A ⊗ R)).hom := by
        rw [turn, MonoidalCategory.whiskerLeft_comp _ (A ◁ η_ L R),
          associator_naturality_right_assoc, Category.assoc]
    _ = 𝟙 _ ⊗≫ (R ◁ η_ L R) ▷ A ⊗≫ ((R ⊗ L) ◁ g ≫ ε_ L R ▷ (A ⊗ R)) ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (R ◁ η_ L R ≫ (α_ R L R).inv ≫ ε_ L R ▷ R) ▷ A ⊗≫ g := by
        rw [whisker_exchange]; monoidal
    _ = g := by
        rw [ExactPairing.coevaluation_evaluation]; monoidal

variable [BraidedCategory C]

/-- The inverse braiding with a dual is the turned braiding. -/
theorem inv_braiding_eq_turn (A L R : C) [ExactPairing L R] :
    (β_ A R).inv = turn A L R (β_ A L).hom := by
  refine (turn_eq_of_coevaluation A L R _ _ ?_).symm
  have h0 := BraidedCategory.braiding_naturality_right A (η_ L R)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h0
  have h2 := congrArg (· ≫ (α_ L R A).hom ≫ L ◁ (β_ A R).inv) h0
  simpa using h2

/-- The braiding of a dual is the turned inverse braiding. -/
theorem braiding_eq_turn (A L R : C) [ExactPairing L R] :
    (β_ R A).hom = turn A L R (β_ L A).inv := by
  refine (turn_eq_of_coevaluation A L R _ _ ?_).symm
  have h0 := BraidedCategory.braiding_inv_naturality_right A (η_ L R)
  rw [BraidedCategory.braiding_tensor_left_inv, braiding_inv_tensorUnit_left] at h0
  have h2 := congrArg (· ≫ (α_ L R A).hom ≫ L ◁ (β_ R A).hom) h0
  simpa using h2

variable {R : Type w} [CommRing R] [Preadditive C] [Linear R C]

/-- Objects `X` and `X'`, dual on both sides, with the local relations: the crossing relation,
the curls of `X` on both sides equal to an invertible scalar, and a loop equal to a scalar. -/
structure SkeinData (X X' : C) [ExactPairing X X'] [ExactPairing X' X] (x : Rˣ) (z δ : R)
    (κ : Rˣ) : Prop where
  crossing : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X)
  curlRight : Pivotal.rightPartialTrace X X' (β_ X X).hom = (κ : R) • 𝟙 X
  curlLeft : Pivotal.leftPartialTrace X X' (β_ X X).hom = (κ : R) • 𝟙 X
  circle : η_ X X' ≫ ε_ X' X = δ • 𝟙 (𝟙_ C)

namespace STree

variable [MonoidalPreadditive C] [MonoidalLinear R C] {X X' : C} {c : X ⊗ X' ⟶ 𝟙_ C}

/-- A turned admissible morphism is admissible, for an admissible cup and cap. -/
theorem isAdmissible_turn {A L M : STree} [ExactPairing (L.obj X X') (M.obj X X')]
    (hη : IsAdmissible X X' c R .unit (.tensor L M) (η_ (L.obj X X') (M.obj X X')))
    (hε : IsAdmissible X X' c R (.tensor M L) .unit (ε_ (L.obj X X') (M.obj X X')))
    {m : A.obj X X' ⊗ L.obj X X' ⟶ L.obj X X' ⊗ A.obj X X'}
    (hm : IsAdmissible X X' c R (.tensor A L) (.tensor L A) m) :
    IsAdmissible X X' c R (.tensor M A) (.tensor A M)
      (Homfly.turn (A.obj X X') (L.obj X X') (M.obj X X') m) :=
  (isAdmissible_rightUnitor (.tensor M A)).2.comp <|
    (hη.whiskerLeft (.tensor M A)).comp <| (isAdmissible_associator M A (.tensor L M)).1.comp <|
      (((isAdmissible_associator A L M).2.comp <|
          (hm.whiskerRight M).comp (isAdmissible_associator L A M).1).whiskerLeft M).comp <|
        (isAdmissible_associator M L (.tensor A M)).2.comp <|
          (hε.whiskerRight (.tensor A M)).comp (isAdmissible_leftUnitor (.tensor A M)).1

end STree

namespace SkeinData

open STree

variable [MonoidalPreadditive C] [MonoidalLinear R C] {X X' : C} [ExactPairing X X']
  [ExactPairing X' X] {x κ : Rˣ} {z δ : R}

/-- The loop closed on the left is the loop closed on the right. -/
theorem circle_left (D : SkeinData X X' x z δ κ) : η_ X' X ≫ ε_ X X' = δ • 𝟙 (𝟙_ C) := by
  rw [← D.circle, ← Pivotal.coevaluation_comp_leftPartialTrace_braiding_hom X X',
    ← Pivotal.rightPartialTrace_braiding_hom_comp_evaluation X X', D.curlLeft, D.curlRight]
  simp

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The curl on the right as a morphism of two points. -/
theorem curlRight' (D : SkeinData X X' x z δ κ) :
    X ◁ η_ X X' ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ ε_ X' X =
      (κ : R) • 𝟙 (X ⊗ 𝟙_ C) := by
  have h := congrArg (fun g => (ρ_ X).hom ≫ g ≫ (ρ_ X).inv) D.curlRight
  simpa [Pivotal.rightPartialTrace] using h

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The curl on the left is the closure of the first strand. -/
theorem curlLeft' (D : SkeinData X X' x z δ κ) :
    loopTrace (η_ X' X) (ε_ X X') (β_ X X).hom = (κ : R) • 𝟙 X :=
  D.curlLeft

/-- The cups and caps of `X` and `X'` are admissible. -/
theorem isAdmissible_cups (D : SkeinData X X' x z δ κ) :
    IsAdmissible X X' (ε_ X' X) R .unit (.tensor .pos .neg) (η_ X X') ∧
      IsAdmissible X X' (ε_ X' X) R (.tensor .neg .pos) .unit (ε_ X X') ∧
      IsAdmissible X X' (ε_ X' X) R .unit (.tensor .neg .pos) (η_ X' X) ∧
      IsAdmissible X X' (ε_ X' X) R (.tensor .pos .neg) .unit (ε_ X' X) :=
  ⟨isAdmissible_cupRight D.curlRight',
    isAdmissible_capLeft D.crossing D.circle_left D.curlLeft'
      (ExactPairing.evaluation_coevaluation X' X),
    isAdmissible_cupLeft (ExactPairing.coevaluation_evaluation X' X),
    isAdmissible_capRight κ.isUnit D.crossing D.circle_left D.curlLeft'⟩

/-- **All crossings of `X` and `X'` are admissible.** -/
theorem isAdmissible_crossings (D : SkeinData X X' x z δ κ) (A B : STree)
    (hA : A = .pos ∨ A = .neg) (hB : B = .pos ∨ B = .neg) :
    IsAdmissible X X' (ε_ X' X) R (.tensor A B) (.tensor B A)
        (β_ (A.obj X X') (B.obj X X')).hom ∧
      IsAdmissible X X' (ε_ X' X) R (.tensor B A) (.tensor A B)
        (β_ (A.obj X X') (B.obj X X')).inv := by
  obtain ⟨hη, hε, hη', hε'⟩ := D.isAdmissible_cups
  have pp : IsAdmissible X X' (ε_ X' X) R (.tensor .pos .pos) (.tensor .pos .pos) (β_ X X).hom ∧
      IsAdmissible X X' (ε_ X' X) R (.tensor .pos .pos) (.tensor .pos .pos) (β_ X X).inv :=
    isAdmissible_crossing
  have pn' : IsAdmissible X X' (ε_ X' X) R (.tensor .neg .pos) (.tensor .pos .neg)
      (β_ X X').inv := by
    rw [inv_braiding_eq_turn X X X']
    exact isAdmissible_turn (A := .pos) (L := .pos) (M := .neg) hη hε pp.1
  have np : IsAdmissible X X' (ε_ X' X) R (.tensor .neg .pos) (.tensor .pos .neg)
      (β_ X' X).hom := by
    rw [braiding_eq_turn X X X']
    exact isAdmissible_turn (A := .pos) (L := .pos) (M := .neg) hη hε pp.2
  have nn' : IsAdmissible X X' (ε_ X' X) R (.tensor .neg .neg) (.tensor .neg .neg)
      (β_ X' X').inv := by
    rw [inv_braiding_eq_turn X' X X']
    exact isAdmissible_turn (A := .neg) (L := .pos) (M := .neg) hη hε np
  have nn : IsAdmissible X X' (ε_ X' X) R (.tensor .neg .neg) (.tensor .neg .neg)
      (β_ X' X').hom := by
    rw [braiding_eq_turn X' X X']
    exact isAdmissible_turn (A := .neg) (L := .pos) (M := .neg) hη hε pn'
  have np' : IsAdmissible X X' (ε_ X' X) R (.tensor .pos .neg) (.tensor .neg .pos)
      (β_ X' X).inv := by
    rw [inv_braiding_eq_turn X' X' X]
    exact isAdmissible_turn (A := .neg) (L := .neg) (M := .pos) hη' hε' nn
  have pn : IsAdmissible X X' (ε_ X' X) R (.tensor .pos .neg) (.tensor .neg .pos)
      (β_ X X').hom := by
    rw [braiding_eq_turn X' X' X]
    exact isAdmissible_turn (A := .neg) (L := .neg) (M := .pos) hη' hε' nn'
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact pp
  · exact ⟨pn, pn'⟩
  · exact ⟨np, np'⟩
  · exact ⟨nn, nn'⟩

end SkeinData

end Homfly
