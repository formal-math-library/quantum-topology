/-
The pairing and the copairing of a Frobenius algebra.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.MonoidalComp

/-!
# The pairing of a Frobenius algebra

The pairing `μ ≫ ε` and the copairing `η ≫ Δ` of a Frobenius algebra are not degenerate, and a
strand beside them may be multiplied to either factor.

## Main results

* `FurtherTheory.RTDefect.bijective_copairingWith`, `FurtherTheory.RTDefect.bijective_pairingWith`:
  morphisms between the unit and two copies of the algebra are its endomorphisms.
* `FurtherTheory.RTDefect.pairing_rotate`, `FurtherTheory.RTDefect.copairing_rotate`,
  `FurtherTheory.RTDefect.copairing_slide`: strands in front of them.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace FurtherTheory.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {A : B} [FrobeniusObj A]

/-- Multiplication of the first factor of the copairing from the left. -/
theorem copairing_mul_left :
    A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = (ρ_ A).hom ≫ Δ[A] := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← FrobeniusObj.mul_comul',
    MonObj.mul_one_assoc]

/-- Multiplication of the second factor from the right. -/
theorem copairing_mul_right :
    (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = (λ_ A).hom ≫ Δ[A] := by
  rw [comp_whiskerRight, Category.assoc, ← FrobeniusObj.mul_comul, MonObj.one_mul_assoc]

/-- The first zigzag identity. -/
theorem copairing_pairing :
    A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
  have h := congrArg (· ≫ ε[A] ▷ A) (copairing_mul_left (A := A))
  simp only [Category.assoc, ComonObj.counit_comul] at h
  rw [comp_whiskerRight]
  exact h

/-- The second zigzag identity. -/
theorem copairing_pairing' :
    (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) = (λ_ A).hom ≫ (ρ_ A).inv := by
  have h := congrArg (· ≫ A ◁ ε[A]) (copairing_mul_right (A := A))
  simp only [Category.assoc, ComonObj.comul_counit] at h
  rw [MonoidalCategory.whiskerLeft_comp]
  exact h

/-- The duality of a Frobenius algebra with itself. -/
abbrev selfPairing (A : B) [FrobeniusObj A] : ExactPairing A A where
  coevaluation' := η[A] ≫ Δ[A]
  evaluation' := μ[A] ≫ ε[A]
  coevaluation_evaluation' := copairing_pairing
  evaluation_coevaluation' := copairing_pairing'

/-- A copairing that is closed again is a straight strand. -/
theorem copairing_close {X Z : B} (m : X ⊗ A ⟶ Z) :
    ((ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ m ▷ A) ▷ A ≫ (α_ Z A A).hom ≫
      Z ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ Z).hom = m := by
  calc _ = 𝟙 _ ⊗≫ X ◁ (η[A] ≫ Δ[A]) ▷ A ⊗≫ (m ▷ (A ⊗ A) ≫ Z ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A])) ⊗≫ m := by
      rw [← whisker_exchange]; monoidal
    _ = m := by rw [copairing_pairing']; monoidal

/-- The copairing is not degenerate. -/
theorem copairing_injective {X Z : B} {m m' : X ⊗ A ⟶ Z}
    (h : X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ m ▷ A =
      X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ m' ▷ A) : m = m' := by
  rw [← copairing_close m, h, copairing_close m']

/-- The pairing is not degenerate. -/
theorem pairing_injective {X : B} {m m' : X ⟶ A}
    (h : m ▷ A ≫ μ[A] ≫ ε[A] = m' ▷ A ≫ μ[A] ≫ ε[A]) : m = m' := by
  have key (m : X ⟶ A) : (ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫
      (m ▷ A ≫ μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom = m := by
    calc _ = 𝟙 _ ⊗≫ (X ◁ (η[A] ≫ Δ[A]) ≫ m ▷ (A ⊗ A)) ⊗≫ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = m ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = m := by rw [copairing_pairing]; monoidal
  rw [← key m, h, key m']

/-- The copairing with an endomorphism on its first factor. -/
abbrev copairingWith (g : A ⟶ A) : 𝟙_ B ⟶ A ⊗ A ⊗ 𝟙_ B :=
  (η[A] ≫ Δ[A] ≫ g ▷ A) ≫ A ◁ (ρ_ A).inv

/-- The pairing with an endomorphism on its first factor. -/
abbrev pairingWith (g : A ⟶ A) : A ⊗ A ⊗ 𝟙_ B ⟶ 𝟙_ B :=
  A ◁ (ρ_ A).hom ≫ g ▷ A ≫ μ[A] ≫ ε[A]

/-- Every morphism from the unit to two copies of the algebra is the copairing with exactly one
endomorphism. -/
theorem bijective_copairingWith : Function.Bijective (copairingWith (A := A)) := by
  let close (c : 𝟙_ B ⟶ A ⊗ A ⊗ 𝟙_ B) : A ⟶ A :=
    (λ_ A).inv ≫ (c ≫ A ◁ (ρ_ A).hom) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom
  refine Function.bijective_iff_has_inverse.2 ⟨close, fun g => ?_, fun f => ?_⟩
  · calc _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ A ⊗≫ (g ▷ (A ⊗ A) ≫ A ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by
          simp only [close]; monoidal
      _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A])) ⊗≫ g := by
        rw [← whisker_exchange]; monoidal
      _ = g := by rw [copairing_pairing']; monoidal
  · have h : (f ≫ A ◁ (ρ_ A).hom) ≫ A ◁ (ρ_ A).inv = f := by simp
    calc _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ (η[A] ≫ Δ[A]) ≫ (f ≫ A ◁ (ρ_ A).hom) ▷ (A ⊗ A)) ⊗≫
          A ◁ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by simp only [close]; monoidal
      _ = (f ≫ A ◁ (ρ_ A).hom) ⊗≫
          A ◁ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = (f ≫ A ◁ (ρ_ A).hom) ≫ A ◁ (ρ_ A).inv := by rw [copairing_pairing]; monoidal
      _ = f := h

/-- Every morphism from two copies of the algebra to the unit is the pairing with exactly one
endomorphism. -/
theorem bijective_pairingWith : Function.Bijective (pairingWith (A := A)) := by
  refine ⟨fun g g' h => pairing_injective ((cancel_epi _).1 h), fun f =>
    ⟨(ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (A ◁ (ρ_ A).inv ≫ f) ▷ A ≫ (λ_ A).hom,
      (Iso.eq_inv_comp (whiskerLeftIso A (ρ_ A))).1
        (Eq.trans ?_ (copairing_close (A ◁ (ρ_ A).inv ≫ f)))⟩⟩
  monoidal

variable [BraidedCategory B]

/-- A strand in front of both factors of the pairing may be multiplied to the first from the left or
to the second from the right. -/
theorem pairing_rotate {t : A ⟶ A} (ht : t ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]) :
    (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] ≫ ε[A] =
      (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
        A ◁ (t ▷ A ≫ (β_ A A).hom ≫ μ[A]) ≫ μ[A] ≫ ε[A] := by
  have h₁ : (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] ≫ ε[A] = A ◁ μ[A] ≫ μ[A] ≫ ε[A] := by
    rw [MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc]
  have h₂ := BraidedCategory.braiding_naturality_right A μ[A]
  rw [BraidedCategory.braiding_tensor_right_hom] at h₂
  have h₃ : t ▷ (A ⊗ A) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom =
      (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ t ▷ A := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
      associator_naturality_middle]
  conv_lhs => rw [h₁, ← ht, whisker_exchange_assoc, reassoc_of% h₂]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc, reassoc_of% h₃]

/-- A strand in front of the copairing may be multiplied to the first factor from the right or to
the second from the left. -/
theorem copairing_rotate {t : A ⟶ A} (ht : t ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]) :
    A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (t ▷ A ≫ (β_ A A).hom ≫ μ[A]) ▷ A =
      A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
  let _ := selfPairing A
  have h₀ : A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
      A ◁ (β_ A A).hom = (ρ_ A).hom ≫ (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom := by
    have h := BraidedCategory.braiding_naturality_right A (η[A] ≫ Δ[A])
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    rw [← cancel_mono (α_ A A A).inv]
    simpa using h
  refine (cancel_epi (ρ_ A).inv).1 ((tensorRightHomEquiv A A A A).symm.injective ?_)
  trans t ▷ A ≫ (β_ A A).hom ≫ μ[A]
  · exact copairing_close (t ▷ A ≫ (β_ A A).hom ≫ μ[A])
  · change _ = ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
      (α_ A A A).hom ≫ A ◁ μ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom
    have h₁ := (cancel_epi _).1 (pairing_rotate ht)
    symm
    calc _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
          (α_ A A A).hom) ▷ A ⊗≫ A ◁ (μ[A] ▷ A ≫ μ[A] ≫ ε[A]) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (β_ A A).hom) ▷ A ⊗≫
          A ◁ (A ◁ (t ▷ A ≫ (β_ A A).hom ≫ μ[A]) ≫ μ[A] ≫ ε[A]) ⊗≫ 𝟙 _ := by
        rw [h₁]; monoidal
      _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ (A ⊗ A) ≫ (A ⊗ A) ◁ (t ▷ A ≫ (β_ A A).hom ≫ μ[A])) ⊗≫
          A ◁ (μ[A] ≫ ε[A]) ⊗≫ 𝟙 _ := by
        rw [h₀]; monoidal
      _ = (t ▷ A ≫ (β_ A A).hom ≫ μ[A]) ⊗≫
          ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [copairing_pairing']; monoidal

/-- The strand in front of the copairing passes both factors. -/
theorem copairing_slide :
    A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
      A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
        A ◁ ((β_ A A).hom ≫ μ[A]) := by
  have h := BraidedCategory.braiding_naturality_right A (η[A] ≫ Δ[A])
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  have h' := congrArg (· ≫ (α_ A A A).hom ≫ A ◁ μ[A]) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h'
  rw [copairing_mul_left, MonoidalCategory.whiskerLeft_comp A (β_ A A).hom μ[A], h',
    copairing_mul_right, Iso.inv_hom_id_assoc]

end FurtherTheory.RTDefect
