import Canon.Lemmas.FurtherTheory.SphereLinkValue.PairTurn
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.TensorCat.DualCoendAntipode

/-!
# Turning some pairs of ends

A tangle that turns some of the pairs of ends makes of the cups below it the cups of the other
direction, and acts on the coend by the antipode.

## Main definitions and results

* `FurtherTheory.turned_comp_endLeg`: a turned pair acts by the antipode.
* `FurtherTheory.turnPairs`: the tangle that turns some of the pairs.
* `FurtherTheory.cutCups_comp_turnPairs`: the cups below it.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat

namespace FurtherTheory

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- The comparison of the duals of `ᘁX`, after the twist, is the loop of `X` through the inverse
braiding. -/
theorem dualComparison_comp_leftAdjointMate (hθ : TensorCat.IsRibbon θ) (X : C)
    {t : (ᘁX : C) ⟶ (ᘁX : C)} (ht : θ.hom.app (ᘁX : C) = t) :
    (dualComparison θ (ᘁX : C)).hom ≫ (ᘁt) = (leftDualIso X).inv ≫
      TensorCat.leftDualLoop X (β_ X (ᘁX : C)).inv := by
  apply Pivotal.eq_of_whiskerLeft_comp_evaluation_eq (X := (ᘁX : C)) (X' := (ᘁ(ᘁX : C) : C))
  have h₁ : (ᘁX : C) ◁ (dualComparison θ (ᘁX : C)).hom ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) =
      t ▷ ((ᘁX : C)ᘁ : C) ≫ (β_ (ᘁX : C) ((ᘁX : C)ᘁ : C)).hom ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) := by
    subst ht
    exact whiskerLeft_leftDualIso_comp (TensorCat.twistedPairing θ (ᘁX : C)) _
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, TensorCat.whiskerLeft_leftDualLoop_comp_evaluation,
    leftAdjointMate_comp_evaluation, whisker_exchange_assoc, h₁]
  have h₂ : t ▷ ((ᘁX : C)ᘁ : C) ≫ t ▷ ((ᘁX : C)ᘁ : C) ≫
      (β_ (ᘁX : C) ((ᘁX : C)ᘁ : C)).hom ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) =
        (β_ ((ᘁX : C)ᘁ : C) (ᘁX : C)).inv ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) := by
    subst ht
    exact (congrArg ((θ.app (ᘁX : C)).hom ▷ ((ᘁX : C)ᘁ : C) ≫ ·)
      (hθ.twistedPairing_evaluation_eq (ᘁX : C))).trans (hom_inv_whiskerRight_assoc _ _ _)
  have h₃ : (leftDualIso X).inv ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) := by
    have h : (leftDualIso X).hom ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) ((ᘁX : C)ᘁ : C) = ε_ (ᘁX : C) X :=
      rightDualIso_comp_evaluation _ _
    rw [← h, inv_hom_whiskerRight_assoc]
  rw [h₂, BraidedCategory.braiding_inv_naturality_right_assoc, h₃]

variable {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {γ : F ⟶ F}

/-- A turned pair acts on the coend by the antipode. -/
theorem turned_comp_endLeg (hθ : TensorCat.IsRibbon θ)
    (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ) (X : C) {t : (ᘁX : C) ⟶ (ᘁX : C)}
    (ht : θ.hom.app (ᘁX : C) = t) :
    (((ᘁX : C)ᘁ : C) ◁ t ≫ (β_ ((ᘁX : C)ᘁ : C) (ᘁX : C)).hom) ≫
      ((leftDualIso (ᘁX : C)).hom ⊗ₘ (dualComparison θ (ᘁX : C)).hom) ≫ endLeg i (ᘁX : C) =
        endLeg i X ≫ γ := by
  have h₁ : i X ≫ γ = ((β_ X (ᘁX : C)).hom ≫
      (ᘁX : C) ◁ TensorCat.leftDualLoop X (β_ X (ᘁX : C)).inv) ≫ i (ᘁX : C) := hγ.2 X
  have h₂ : t ▷ (ᘁ(ᘁX : C) : C) ≫ i (ᘁX : C) = (ᘁX : C) ◁ (ᘁt) ≫ i (ᘁX : C) := hγ.1.1 t
  rw [endLeg, endLeg, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [hom_inv_whiskerRight_assoc, h₁, BraidedCategory.braiding_naturality_right_assoc,
    ← whisker_exchange_assoc, h₂, ← MonoidalCategory.whiskerLeft_comp_assoc,
    dualComparison_comp_leftAdjointMate hθ X ht]
  simp

/-! ### Turning some of the pairs -/

/-- The flags of the ends of `m` pairs of which those with `δ` true are to be turned. -/
def endFlags : (m : ℕ) → (Fin m → Bool) → List Bool
  | 0, _ => []
  | m + 1, δ => δ 0 :: δ 0 :: endFlags m fun j => δ j.succ

/-- The directions of the ends of `m` pairs of which those with `δ` true are turned. -/
def turnedWord : (m : ℕ) → (Fin m → Bool) → List Bool
  | 0, _ => []
  | m + 1, δ => δ 0 :: (!δ 0) :: turnedWord m fun j => δ j.succ

theorem zipWith_endFlags : ∀ (m : ℕ) (δ : Fin m → Bool),
    List.zipWith xor (endFlags m δ) (cutWord m) = turnedWord m δ
  | 0, _ => rfl
  | m + 1, _ => congrArg₂ List.cons (Bool.xor_false _) (congrArg₂ List.cons (Bool.xor_true _)
      (zipWith_endFlags m _))

/-- A pair that is turned when `b` is true. -/
noncomputable def turnIf : (b : Bool) → FramedHom [false, true] [b, !b]
  | false => FramedHom.strands [false, true]
  | true => pairTurn

/-- The pairs with `δ` true are turned. -/
noncomputable def turnPairs : (m : ℕ) → (δ : Fin m → Bool) →
    FramedHom (cutWord m) (turnedWord m δ)
  | 0, _ => FramedHom.strands []
  | m + 1, δ => FramedHom.stacking.tensor (turnIf (δ 0)) (turnPairs m fun j => δ j.succ)

/-- The cups below the turned pairs. -/
noncomputable def turnedCups : (m : ℕ) → (δ : Fin m → Bool) → FramedHom [] (turnedWord m δ)
  | 0, _ => FramedHom.strands []
  | m + 1, δ => FramedHom.stacking.tensor (u := []) (FramedHom.cup (δ 0))
      (turnedCups m fun j => δ j.succ)

theorem cup_comp_turnIf : ∀ b : Bool, FramedHom.stacking.comp (u := []) (v := [false, true])
    (FramedHom.cup false) (turnIf b) = FramedHom.cup b
  | false => FramedHom.stacking.comp_strands (v := [false, true]) (FramedHom.cup false)
  | true => cup_comp_pairTurn

theorem cutCups_comp_turnPairs : ∀ (m : ℕ) (δ : Fin m → Bool) {D : FramedHom [] (cutWord m)},
    D = cutCups m → FramedHom.stacking.comp D (turnPairs m δ) = turnedCups m δ
  | 0, _, D, h => by
    subst h
    exact FramedHom.stacking.strands_comp _
  | m + 1, δ, D, h => by
    obtain ⟨D', hD'⟩ : ∃ D' : FramedHom [] (cutWord m), D' = cutCups m := ⟨_, rfl⟩
    have e : D = FramedHom.stacking.tensor (u := []) (FramedHom.cup false) D' := by
      rw [h, hD']
      exact (Category.id_comp _)
    rw [e]
    exact (FramedHom.stacking.tensor_comp (u := []) (v := [false, true]) (x := [])
      _ _ _ _).symm.trans (congrArg₂ _ (cup_comp_turnIf _) (cutCups_comp_turnPairs m _ hD'))

end FurtherTheory
