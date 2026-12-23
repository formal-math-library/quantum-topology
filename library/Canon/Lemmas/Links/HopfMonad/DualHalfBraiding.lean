/-
Duals of half-braidings.
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duals of half-braidings

* `Published.HopfMonad.leftTranspose`, `Published.HopfMonad.rightTranspose`: the left and the right
  dual of a morphism that moves an object past a dual.
* `Published.HopfMonad.leftTranspose_halfBraiding`,
  `Published.HopfMonad.rightTranspose_halfBraiding`: the dual of a half-braiding commutes with the
  evaluation.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory

namespace Published.HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The left dual `∨f : ∨W ⊗ Y ⟶ Y ⊗ ∨X` of a morphism `f : X ⊗ Y∨ ⟶ Y∨ ⊗ W`. -/
def leftTranspose {X W Y : C} (f : X ⊗ (ᘁY : C) ⟶ (ᘁY : C) ⊗ W) : (Wᘁ : C) ⊗ Y ⟶ Y ⊗ (Xᘁ : C) :=
  @rightAdjointMate C _ _ (X ⊗ (ᘁY : C)) ((ᘁY : C) ⊗ W) ⟨Y ⊗ (Xᘁ : C)⟩ ⟨(Wᘁ : C) ⊗ Y⟩ f

/-- The pairing of the left dual of a morphism. -/
theorem leftTranspose_evaluation {X W Y : C} (f : X ⊗ (ᘁY : C) ⟶ (ᘁY : C) ⊗ W) :
    leftTranspose f ▷ (X ⊗ (ᘁY : C)) ⊗≫ Y ◁ ε_ X (Xᘁ : C) ▷ (ᘁY : C) ⊗≫ ε_ (ᘁY : C) Y =
      ((Wᘁ : C) ⊗ Y) ◁ f ⊗≫ (Wᘁ : C) ◁ ε_ (ᘁY : C) Y ▷ W ⊗≫ ε_ W (Wᘁ : C) := by
  have h : leftTranspose f ▷ (X ⊗ (ᘁY : C)) ≫
      (𝟙 _ ⊗≫ Y ◁ (ε_ X (Xᘁ : C) ▷ (ᘁY : C)) ⊗≫ ε_ (ᘁY : C) Y) =
        ((Wᘁ : C) ⊗ Y) ◁ f ≫
          (𝟙 _ ⊗≫ (Wᘁ : C) ◁ (ε_ (ᘁY : C) Y ▷ W) ⊗≫ ε_ W (Wᘁ : C)) :=
    @rightAdjointMate_comp_evaluation C _ _ (X ⊗ (ᘁY : C)) ((ᘁY : C) ⊗ W)
      ⟨Y ⊗ (Xᘁ : C)⟩ ⟨(Wᘁ : C) ⊗ Y⟩ f
  calc
    _ = leftTranspose f ▷ (X ⊗ (ᘁY : C)) ≫
          (𝟙 _ ⊗≫ Y ◁ (ε_ X (Xᘁ : C) ▷ (ᘁY : C)) ⊗≫ ε_ (ᘁY : C) Y) := by monoidal
    _ = _ := by rw [h]; monoidal

omit [RigidCategory C] in
/-- A morphism to `Y` is determined by its pairing with a right dual of `Y`. -/
theorem eq_of_whiskerRight_evaluation {A Y Y' : C} [ExactPairing Y' Y] {g g' : A ⟶ Y}
    (h : g ▷ Y' ≫ ε_ Y' Y = g' ▷ Y' ≫ ε_ Y' Y) : g = g' := by
  have e (k : A ⟶ Y) : 𝟙 _ ⊗≫ A ◁ η_ Y' Y ⊗≫ (k ▷ Y' ≫ ε_ Y' Y) ▷ Y ⊗≫ 𝟙 _ = k := by
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ η_ Y' Y ≫ k ▷ (Y' ⊗ Y)) ⊗≫ ε_ Y' Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ k ⊗≫ (Y ◁ η_ Y' Y ⊗≫ ε_ Y' Y ▷ Y) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = k := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [← e g, ← e g', h]

omit [RigidCategory C] in
/-- A morphism to `Y` is determined by its pairing with a left dual of `Y`. -/
theorem eq_of_whiskerLeft_evaluation {A Y Y' : C} [ExactPairing Y Y'] {g g' : A ⟶ Y}
    (h : Y' ◁ g ≫ ε_ Y Y' = Y' ◁ g' ≫ ε_ Y Y') : g = g' := by
  have e (k : A ⟶ Y) : 𝟙 _ ⊗≫ η_ Y Y' ▷ A ⊗≫ Y ◁ (Y' ◁ k ≫ ε_ Y Y') ⊗≫ 𝟙 _ = k := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ Y Y' ▷ A ≫ (Y ⊗ Y') ◁ k) ⊗≫ Y ◁ ε_ Y Y' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ k ⊗≫ (η_ Y Y' ▷ Y ⊗≫ Y ◁ ε_ Y Y') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = k := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [← e g, ← e g', h]

/-- A morphism is determined by its left dual. -/
theorem leftTranspose_injective {X W Y : C} {f g : X ⊗ (ᘁY : C) ⟶ (ᘁY : C) ⊗ W}
    (h : leftTranspose f = leftTranspose g) : f = g := by
  let : HasRightDual (X ⊗ (ᘁY : C)) := ⟨Y ⊗ (Xᘁ : C)⟩
  let : HasRightDual ((ᘁY : C) ⊗ W) := ⟨(Wᘁ : C) ⊗ Y⟩
  refine eq_of_whiskerLeft_evaluation (Y' := (Wᘁ : C) ⊗ Y) ?_
  refine (rightAdjointMate_comp_evaluation f).symm.trans
    (Eq.trans ?_ (rightAdjointMate_comp_evaluation g))
  exact congrArg (fun k => k ▷ (X ⊗ (ᘁY : C)) ≫ _) h

/-- The left dual of a composite with a morphism of `X`. -/
theorem leftTranspose_whiskerRight_comp {X X' W Y : C} (k : X' ⟶ X)
    (f : X ⊗ (ᘁY : C) ⟶ (ᘁY : C) ⊗ W) :
    leftTranspose (k ▷ (ᘁY : C) ≫ f) = leftTranspose f ≫ Y ◁ rightAdjointMate k := by
  refine (tensorRightHomEquiv ((Wᘁ : C) ⊗ Y) X' (X'ᘁ : C) Y).symm.injective ?_
  refine eq_of_whiskerRight_evaluation (Y' := (ᘁY : C)) ?_
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ (leftTranspose (k ▷ (ᘁY : C) ≫ f) ▷ (X' ⊗ (ᘁY : C)) ⊗≫
          Y ◁ ε_ X' (X'ᘁ : C) ▷ (ᘁY : C) ⊗≫ ε_ (ᘁY : C) Y) := by monoidal
    _ = 𝟙 _ ⊗≫ ((Wᘁ : C) ⊗ Y) ◁ k ▷ (ᘁY : C) ⊗≫ (((Wᘁ : C) ⊗ Y) ◁ f ⊗≫
          (Wᘁ : C) ◁ ε_ (ᘁY : C) Y ▷ W ⊗≫ ε_ W (Wᘁ : C)) := by
      rw [leftTranspose_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (((Wᘁ : C) ⊗ Y) ◁ k ≫ leftTranspose f ▷ X) ▷ (ᘁY : C) ⊗≫
          Y ◁ ε_ X (Xᘁ : C) ▷ (ᘁY : C) ⊗≫ ε_ (ᘁY : C) Y := by
      rw [← leftTranspose_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ leftTranspose f ▷ X' ▷ (ᘁY : C) ⊗≫
          Y ◁ ((Xᘁ : C) ◁ k ≫ ε_ X (Xᘁ : C)) ▷ (ᘁY : C) ⊗≫ ε_ (ᘁY : C) Y := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← rightAdjointMate_comp_evaluation]; monoidal

omit [RigidCategory C] in
/-- A half-braiding at the unit object is trivial. -/
theorem halfBraiding_unit {M : C} (b : HalfBraiding M) :
    (b.β (𝟙_ C)).hom = (ρ_ M).hom ≫ (λ_ M).inv := by
  let N : Center C := ⟨M, b⟩
  have e := congrArg Center.Hom.f (braiding_tensorUnit_right N)
  rwa [Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at e

/-- The dual of a half-braiding at the right dual of `Y` commutes with the evaluation. -/
theorem leftTranspose_halfBraiding {M : C} (b : HalfBraiding M) (Y : C) :
    (Mᘁ : C) ◁ (b.β Y).hom ⊗≫ leftTranspose (b.β (ᘁY : C)).hom ▷ M ⊗≫ Y ◁ ε_ M (Mᘁ : C) ⊗≫ 𝟙 _ =
      𝟙 _ ⊗≫ ε_ M (Mᘁ : C) ▷ Y ⊗≫ 𝟙 Y := by
  refine eq_of_whiskerRight_evaluation (Y' := (ᘁY : C)) ?_
  calc
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ (b.β Y).hom ▷ (ᘁY : C) ⊗≫
          (leftTranspose (b.β (ᘁY : C)).hom ▷ (M ⊗ (ᘁY : C)) ⊗≫
            Y ◁ ε_ M (Mᘁ : C) ▷ (ᘁY : C) ⊗≫ ε_ (ᘁY : C) Y) := by monoidal
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ ((α_ _ _ _).inv ≫ (b.β Y).hom ▷ (ᘁY : C) ≫ (α_ _ _ _).hom ≫
          Y ◁ (b.β (ᘁY : C)).hom ≫ (α_ _ _ _).inv) ⊗≫
            (Mᘁ : C) ◁ ε_ (ᘁY : C) Y ▷ M ⊗≫ ε_ M (Mᘁ : C) := by
      rw [leftTranspose_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (Mᘁ : C) ◁ ((b.β (Y ⊗ (ᘁY : C))).hom ≫ ε_ (ᘁY : C) Y ▷ M) ⊗≫ ε_ M (Mᘁ : C) := by
      rw [b.monoidal]; monoidal
    _ = _ := by
      rw [← b.naturality, halfBraiding_unit]
      calc
        _ = 𝟙 _ ⊗≫ (((Mᘁ : C) ⊗ M) ◁ ε_ (ᘁY : C) Y ≫ ε_ M (Mᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal

/-- The dual of a half-braiding is the only family that commutes with the evaluation. -/
theorem eq_leftTranspose_halfBraiding {M : C} (b : HalfBraiding M) {Y : C}
    (g : (Mᘁ : C) ⊗ Y ⟶ Y ⊗ (Mᘁ : C))
    (h : (Mᘁ : C) ◁ (b.β Y).hom ⊗≫ g ▷ M ⊗≫ Y ◁ ε_ M (Mᘁ : C) ⊗≫ 𝟙 _ =
      𝟙 _ ⊗≫ ε_ M (Mᘁ : C) ▷ Y ⊗≫ 𝟙 Y) : g = leftTranspose (b.β (ᘁY : C)).hom := by
  refine (tensorRightHomEquiv ((Mᘁ : C) ⊗ Y) M (Mᘁ : C) Y).symm.injective ?_
  have h' := h.trans (leftTranspose_halfBraiding b Y).symm
  have e (k : (Mᘁ : C) ⊗ Y ⟶ Y ⊗ (Mᘁ : C)) :
      (Mᘁ : C) ◁ (b.β Y).hom ⊗≫ k ▷ M ⊗≫ Y ◁ ε_ M (Mᘁ : C) ⊗≫ 𝟙 _ =
        ((Mᘁ : C) ◁ (b.β Y).hom ≫ (α_ _ _ _).inv) ≫
          (tensorRightHomEquiv ((Mᘁ : C) ⊗ Y) M (Mᘁ : C) Y).symm k := by
    dsimp [tensorRightHomEquiv]
    monoidal
  rwa [e, e, cancel_epi] at h'

/-- The right dual `f∨ : W∨ ⊗ Y ⟶ Y ⊗ X∨` of a morphism `f : X ⊗ ∨Y ⟶ ∨Y ⊗ W`. -/
def rightTranspose {X W Y : C} (f : X ⊗ (Yᘁ : C) ⟶ (Yᘁ : C) ⊗ W) : (ᘁW : C) ⊗ Y ⟶ Y ⊗ (ᘁX : C) :=
  @leftAdjointMate C _ _ (X ⊗ (Yᘁ : C)) ((Yᘁ : C) ⊗ W) ⟨Y ⊗ (ᘁX : C)⟩ ⟨(ᘁW : C) ⊗ Y⟩ f

/-- The pairing of the right dual of a morphism. -/
theorem rightTranspose_evaluation {X W Y : C} (f : X ⊗ (Yᘁ : C) ⟶ (Yᘁ : C) ⊗ W) :
    (X ⊗ (Yᘁ : C)) ◁ rightTranspose f ⊗≫ X ◁ ε_ Y (Yᘁ : C) ▷ (ᘁX : C) ⊗≫ ε_ (ᘁX : C) X =
      f ▷ ((ᘁW : C) ⊗ Y) ⊗≫ (Yᘁ : C) ◁ ε_ (ᘁW : C) W ▷ Y ⊗≫ ε_ Y (Yᘁ : C) := by
  have h : (X ⊗ (Yᘁ : C)) ◁ rightTranspose f ≫
      (𝟙 _ ⊗≫ X ◁ (ε_ Y (Yᘁ : C) ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X) =
        f ▷ ((ᘁW : C) ⊗ Y) ≫
          (𝟙 _ ⊗≫ (Yᘁ : C) ◁ (ε_ (ᘁW : C) W ▷ Y) ⊗≫ ε_ Y (Yᘁ : C)) :=
    @leftAdjointMate_comp_evaluation C _ _ (X ⊗ (Yᘁ : C)) ((Yᘁ : C) ⊗ W)
      ⟨Y ⊗ (ᘁX : C)⟩ ⟨(ᘁW : C) ⊗ Y⟩ f
  calc
    _ = (X ⊗ (Yᘁ : C)) ◁ rightTranspose f ≫
          (𝟙 _ ⊗≫ X ◁ (ε_ Y (Yᘁ : C) ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X) := by monoidal
    _ = _ := by rw [h]; monoidal

/-- A morphism is determined by its right dual. -/
theorem rightTranspose_injective {X W Y : C} {f g : X ⊗ (Yᘁ : C) ⟶ (Yᘁ : C) ⊗ W}
    (h : rightTranspose f = rightTranspose g) : f = g := by
  let : HasLeftDual (X ⊗ (Yᘁ : C)) := ⟨Y ⊗ (ᘁX : C)⟩
  let : HasLeftDual ((Yᘁ : C) ⊗ W) := ⟨(ᘁW : C) ⊗ Y⟩
  refine eq_of_whiskerRight_evaluation (Y' := (ᘁW : C) ⊗ Y) ?_
  refine (leftAdjointMate_comp_evaluation f).symm.trans
    (Eq.trans ?_ (leftAdjointMate_comp_evaluation g))
  exact congrArg (fun k => (X ⊗ (Yᘁ : C)) ◁ k ≫ _) h

/-- The right dual of a composite with a morphism of `X`. -/
theorem rightTranspose_whiskerRight_comp {X X' W Y : C} (k : X' ⟶ X)
    (f : X ⊗ (Yᘁ : C) ⟶ (Yᘁ : C) ⊗ W) :
    rightTranspose (k ▷ (Yᘁ : C) ≫ f) = rightTranspose f ≫ Y ◁ leftAdjointMate k := by
  refine (tensorLeftHomEquiv ((ᘁW : C) ⊗ Y) Y (Yᘁ : C) (ᘁX' : C)).symm.injective ?_
  refine eq_of_whiskerLeft_evaluation (Y' := X') ?_
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ ((X' ⊗ (Yᘁ : C)) ◁ rightTranspose (k ▷ (Yᘁ : C) ≫ f) ⊗≫
          X' ◁ ε_ Y (Yᘁ : C) ▷ (ᘁX' : C) ⊗≫ ε_ (ᘁX' : C) X') := by monoidal
    _ = 𝟙 _ ⊗≫ k ▷ ((Yᘁ : C) ⊗ (ᘁW : C) ⊗ Y) ⊗≫ (f ▷ ((ᘁW : C) ⊗ Y) ⊗≫
          (Yᘁ : C) ◁ ε_ (ᘁW : C) W ▷ Y ⊗≫ ε_ Y (Yᘁ : C)) := by
      rw [rightTranspose_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (k ▷ ((Yᘁ : C) ⊗ (ᘁW : C) ⊗ Y) ≫ X ◁ (Yᘁ : C) ◁ rightTranspose f) ⊗≫
          X ◁ ε_ Y (Yᘁ : C) ▷ (ᘁX : C) ⊗≫ ε_ (ᘁX : C) X := by
      rw [← rightTranspose_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ (Yᘁ : C)) ◁ rightTranspose f ⊗≫
          (k ▷ (((Yᘁ : C) ⊗ Y) ⊗ (ᘁX : C)) ≫ X ◁ (ε_ Y (Yᘁ : C) ▷ (ᘁX : C))) ⊗≫
            ε_ (ᘁX : C) X := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ (Yᘁ : C)) ◁ rightTranspose f ⊗≫ X' ◁ ε_ Y (Yᘁ : C) ▷ (ᘁX : C) ⊗≫
          (k ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X' ⊗ (Yᘁ : C)) ◁ rightTranspose f ⊗≫
          X' ◁ (ε_ Y (Yᘁ : C) ▷ (ᘁX : C) ≫ 𝟙_ C ◁ leftAdjointMate k) ⊗≫ ε_ (ᘁX' : C) X' := by
      rw [← leftAdjointMate_comp_evaluation]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The dual of a half-braiding at the left dual of `Y` commutes with the evaluation. -/
theorem rightTranspose_halfBraiding {M : C} (b : HalfBraiding M) (Y : C) :
    M ◁ rightTranspose (b.β (Yᘁ : C)).hom ⊗≫ (b.β Y).hom ▷ (ᘁM : C) ⊗≫ Y ◁ ε_ (ᘁM : C) M ⊗≫ 𝟙 _ =
      𝟙 _ ⊗≫ ε_ (ᘁM : C) M ▷ Y ⊗≫ 𝟙 Y := by
  refine eq_of_whiskerLeft_evaluation (Y' := (Yᘁ : C)) ?_
  rw [← cancel_epi ((b.β (Yᘁ : C)).hom ▷ ((ᘁM : C) ⊗ Y) ≫ (α_ _ _ _).hom)]
  calc
    _ = 𝟙 _ ⊗≫ ((b.β (Yᘁ : C)).hom ▷ ((ᘁM : C) ⊗ Y) ≫
          ((Yᘁ : C) ⊗ M) ◁ rightTranspose (b.β (Yᘁ : C)).hom) ⊗≫
            (Yᘁ : C) ◁ (b.β Y).hom ▷ (ᘁM : C) ⊗≫ ((Yᘁ : C) ⊗ Y) ◁ ε_ (ᘁM : C) M ⊗≫
              ε_ Y (Yᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (M ⊗ (Yᘁ : C)) ◁ rightTranspose (b.β (Yᘁ : C)).hom ⊗≫
          ((α_ _ _ _).inv ≫ (b.β (Yᘁ : C)).hom ▷ Y ≫ (α_ _ _ _).hom ≫
            (Yᘁ : C) ◁ (b.β Y).hom ≫ (α_ _ _ _).inv) ▷ (ᘁM : C) ⊗≫
              (((Yᘁ : C) ⊗ Y) ◁ ε_ (ᘁM : C) M ≫ ε_ Y (Yᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (M ⊗ (Yᘁ : C)) ◁ rightTranspose (b.β (Yᘁ : C)).hom ⊗≫
          ((b.β ((Yᘁ : C) ⊗ Y)).hom ≫ ε_ Y (Yᘁ : C) ▷ M) ▷ (ᘁM : C) ⊗≫ 𝟙_ C ◁ ε_ (ᘁM : C) M ⊗≫
            𝟙 _ := by
      rw [b.monoidal, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((M ⊗ (Yᘁ : C)) ◁ rightTranspose (b.β (Yᘁ : C)).hom ⊗≫
          M ◁ ε_ Y (Yᘁ : C) ▷ (ᘁM : C) ⊗≫ ε_ (ᘁM : C) M) ⊗≫ 𝟙 _ := by
      rw [← b.naturality, halfBraiding_unit]; monoidal
    _ = _ := by
      rw [rightTranspose_evaluation]; monoidal

/-- The dual of a half-braiding is the only family that commutes with the coevaluation. -/
theorem eq_rightTranspose_halfBraiding {M : C} (b : HalfBraiding M) {Y : C}
    (g : (ᘁM : C) ⊗ Y ⟶ Y ⊗ (ᘁM : C))
    (h : 𝟙 Y ⊗≫ η_ (ᘁM : C) M ▷ Y ⊗≫ (ᘁM : C) ◁ (b.β Y).hom ⊗≫ g ▷ M ⊗≫ 𝟙 (Y ⊗ (ᘁM : C) ⊗ M) =
      𝟙 Y ⊗≫ Y ◁ η_ (ᘁM : C) M) : g = rightTranspose (b.β (Yᘁ : C)).hom := by
  set g' := rightTranspose (b.β (Yᘁ : C)).hom with hg'
  calc
    g = 𝟙 _ ⊗≫ (η_ (ᘁM : C) M ▷ (ᘁM : C) ⊗≫ (ᘁM : C) ◁ ε_ (ᘁM : C) M) ▷ Y ⊗≫ g := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁM : C) M ▷ ((ᘁM : C) ⊗ Y) ⊗≫
          (ᘁM : C) ◁ (𝟙 (M ⊗ (ᘁM : C) ⊗ Y) ⊗≫ ε_ (ᘁM : C) M ▷ Y ⊗≫ 𝟙 Y) ⊗≫ g := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ (ᘁM : C) M ▷ ((ᘁM : C) ⊗ Y) ≫ ((ᘁM : C) ⊗ M) ◁ g') ⊗≫
          (ᘁM : C) ◁ (b.β Y).hom ▷ (ᘁM : C) ⊗≫
            (((ᘁM : C) ⊗ Y) ◁ ε_ (ᘁM : C) M ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← rightTranspose_halfBraiding b Y]; monoidal
    _ = 𝟙 _ ⊗≫ g' ⊗≫ (𝟙 Y ⊗≫ η_ (ᘁM : C) M ▷ Y ⊗≫ (ᘁM : C) ◁ (b.β Y).hom ⊗≫ g ▷ M ⊗≫
          𝟙 (Y ⊗ (ᘁM : C) ⊗ M)) ▷ (ᘁM : C) ⊗≫ (Y ⊗ (ᘁM : C)) ◁ ε_ (ᘁM : C) M ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η_ (ᘁM : C) M) g', whisker_exchange g (ε_ (ᘁM : C) M)]; monoidal
    _ = 𝟙 _ ⊗≫ g' ⊗≫ Y ◁ (η_ (ᘁM : C) M ▷ (ᘁM : C) ⊗≫ (ᘁM : C) ◁ ε_ (ᘁM : C) M) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = g' := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Published.HopfMonad
