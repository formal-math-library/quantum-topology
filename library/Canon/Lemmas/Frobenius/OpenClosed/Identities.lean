/-
Identities of knowledgeable Frobenius objects used by the open-closed state sum.
-/
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Identities of knowledgeable Frobenius objects

The copairing `η ≫ Δ` of a Frobenius object inverts the pairing `μ ≫ ε`, and it is symmetric when
the pairing is. For a knowledgeable Frobenius object `(A, C, ι, ι*)` this gives the rules by which
the state sum of an open-closed surface changes when two boundary pieces are glued.

## Main results

* `OpenClosedTFT.StateSum.copairing_braiding`: the copairing is symmetric.
* `OpenClosedTFT.StateSum.glue_differentCycles`: gluing intervals on different boundary cycles
  of one component gives one cycle and one handle.
* `OpenClosedTFT.StateSum.glue_sameCycle`: gluing intervals on one boundary cycle cuts it in two.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj

universe v u

namespace OpenClosedTFT.StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The copairing `η ≫ Δ` of a Frobenius object. -/
abbrev copairing (X : V) [FrobeniusObj X] : 𝟙_ V ⟶ X ⊗ X := η[X] ≫ Δ[X]

/-- The pairing `μ ≫ ε` of a Frobenius object. -/
abbrev pairing (X : V) [FrobeniusObj X] : X ⊗ X ⟶ 𝟙_ V := μ[X] ≫ ε[X]

/-- The handle `η ≫ Δ ≫ μ` of a Frobenius object. -/
abbrev handle (X : V) [FrobeniusObj X] : 𝟙_ V ⟶ X := copairing X ≫ μ[X]

section Frobenius

variable (X : V) [FrobeniusObj X]

/-- The comultiplication is multiplication with the copairing from the right. -/
theorem comul_eq_copairing_right :
    Δ[X] = (ρ_ X).inv ≫ X ◁ copairing X ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  rw [whiskerLeft_comp, Category.assoc, ← FrobeniusObj.mul_comul' X, mul_one_assoc,
    Iso.inv_hom_id_assoc]

/-- The comultiplication is multiplication with the copairing from the left. -/
theorem comul_eq_copairing_left :
    Δ[X] = (λ_ X).inv ≫ copairing X ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] := by
  rw [comp_whiskerRight, Category.assoc, ← FrobeniusObj.mul_comul X, one_mul_assoc,
    Iso.inv_hom_id_assoc]

/-- The copairing and the pairing cancel, the copairing on the right. -/
theorem zigzag_right :
    (X ◁ copairing X ⊗≫ pairing X ▷ X : X ⊗ 𝟙_ V ⟶ 𝟙_ V ⊗ X) = (ρ_ X).hom ≫ (λ_ X).inv := by
  rw [← counit_comul X, comul_eq_copairing_right X]
  monoidal

/-- The copairing and the pairing cancel, the copairing on the left. -/
theorem zigzag_left :
    (copairing X ▷ X ⊗≫ X ◁ pairing X : 𝟙_ V ⊗ X ⟶ X ⊗ 𝟙_ V) = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← comul_counit X, comul_eq_copairing_left X]
  monoidal

/-- A morphism into a Frobenius object is recovered from its pairing. -/
theorem eq_of_pairing {Y : V} (f : Y ⟶ X) :
    f = (ρ_ Y).inv ≫ Y ◁ copairing X ⊗≫ (f ▷ X ≫ pairing X) ▷ X ≫ (λ_ X).hom := by
  symm
  calc _ = 𝟙 _ ⊗≫ ((Y ◁ copairing X) ≫ f ▷ (X ⊗ X)) ⊗≫ pairing X ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ 𝟙_ V ⊗≫ (X ◁ copairing X ⊗≫ pairing X ▷ X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [zigzag_right]; monoidal

/-- Morphisms into a Frobenius object with the same pairing are equal. -/
theorem pairing_cancel {Y : V} {f g : Y ⟶ X} (h : f ▷ X ≫ pairing X = g ▷ X ≫ pairing X) :
    f = g := by
  rw [eq_of_pairing X f, h, ← eq_of_pairing X g]

/-- Gluing two pairings along one factor of each gives one pairing. -/
theorem pairing_glue :
    ((X ◁ copairing X) ▷ X ⊗≫ (pairing X ⊗ₘ pairing X) ≫ (λ_ (𝟙_ V)).hom :
      (X ⊗ 𝟙_ V) ⊗ X ⟶ 𝟙_ V) = (ρ_ X).hom ▷ X ≫ pairing X := by
  calc _ = 𝟙 _ ⊗≫ (X ◁ copairing X ⊗≫ pairing X ▷ X) ▷ X ⊗≫ pairing X := by
        rw [tensorHom_def]; monoidal
    _ = _ := by rw [zigzag_right]; monoidal

end Frobenius

variable [SymmetricCategory V]

/-- The copairing of a symmetric Frobenius object is symmetric. -/
theorem copairing_braiding (X : V) [FrobeniusObj X] [IsSymmetricFrobeniusObj X] :
    copairing X ≫ (β_ X X).hom = copairing X := by
  have hp : (β_ X X).hom ≫ pairing X = pairing X :=
    IsSymmetricFrobeniusObj.braiding_mul_counit X
  -- evaluation behind a factor is evaluation in front of it, conjugated by the braiding
  have hslide : (α_ X X X).hom ≫ X ◁ pairing X = 𝟙 _ ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫
      pairing X ▷ X ⊗≫ 𝟙 _ := by
    calc _ = (α_ X X X).hom ≫ X ◁ pairing X ≫ (β_ X (𝟙_ V)).hom ⊗≫ 𝟙 _ := by
          rw [braiding_tensorUnit_right]; monoidal
      _ = (α_ X X X).hom ≫ (X ◁ pairing X ≫ (β_ X (𝟙_ V)).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = (α_ X X X).hom ≫ (β_ X (X ⊗ X)).hom ≫ pairing X ▷ X ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_naturality_right]; monoidal
      _ = _ := by rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
  have hz : ((copairing X ≫ (β_ X X).hom) ▷ X ⊗≫ X ◁ pairing X : 𝟙_ V ⊗ X ⟶ X ⊗ 𝟙_ V) =
      (λ_ X).hom ≫ (ρ_ X).inv := by
    calc _ = (copairing X ≫ (β_ X X).hom) ▷ X ≫ ((α_ X X X).hom ≫ X ◁ pairing X) := by monoidal
      _ = 𝟙 _ ⊗≫ copairing X ▷ X ⊗≫ ((β_ X X).hom ≫ (β_ X X).hom) ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫
          ((β_ X X).hom ≫ pairing X) ▷ X ⊗≫ 𝟙 _ := by rw [hslide, hp]; monoidal
      _ = 𝟙 _ ⊗≫ (copairing X ▷ X ≫ (β_ (X ⊗ X) X).hom) ⊗≫ pairing X ▷ X ⊗≫ 𝟙 _ := by
          rw [SymmetricCategory.symmetry, BraidedCategory.braiding_tensor_left_hom]; monoidal
      _ = (β_ (𝟙_ V) X).hom ≫ (X ◁ copairing X ⊗≫ pairing X ▷ X) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_naturality_left]; monoidal
      _ = _ := by rw [zigzag_right, braiding_tensorUnit_left]; monoidal
  calc _ = 𝟙 _ ⊗≫ (copairing X ≫ (β_ X X).hom) ⊗≫ X ◁ ((ρ_ X).hom ≫ (λ_ X).inv) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((copairing X ≫ (β_ X X).hom) ▷ 𝟙_ V ≫ (X ⊗ X) ◁ copairing X) ⊗≫
        X ◁ pairing X ▷ X ⊗≫ 𝟙 _ := by rw [← zigzag_right]; monoidal
    _ = 𝟙 _ ⊗≫ copairing X ⊗≫
        ((copairing X ≫ (β_ X X).hom) ▷ X ⊗≫ X ◁ pairing X) ▷ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hz]; monoidal

section Knowledgeable

variable {A C : V} [FrobeniusObj A] [FrobeniusObj C] [IsSymmetricFrobeniusObj A] [IsCommMonObj C]
  (ι : C ⟶ A) (ιStar : A ⟶ C) [IsKnowledgeable A C ι ιStar]

/-- The adjointness equation with the closed factor behind. -/
theorem duality_braided :
    ιStar ▷ C ≫ pairing C = A ◁ ι ≫ pairing A := by
  have hC : (β_ C C).hom ≫ pairing C = pairing C := by simp [pairing]
  calc _ = (β_ A C).hom ≫ C ◁ ιStar ≫ pairing C := by
        rw [← BraidedCategory.braiding_naturality_left_assoc, hC]
    _ = (β_ A C).hom ≫ ι ▷ A ≫ pairing A := by rw [IsKnowledgeable.duality (A := A) (C := C) (ι := ι) (ιStar := ιStar)]
    _ = _ := by
        rw [← BraidedCategory.braiding_naturality_right_assoc,
          IsSymmetricFrobeniusObj.braiding_mul_counit]

/-- The adjoint is linear over the closed algebra. -/
theorem ιStar_linear : A ◁ ι ≫ μ[A] ≫ ιStar = ιStar ▷ C ≫ μ[C] := by
  refine pairing_cancel C ?_
  calc _ = (A ◁ ι ≫ μ[A]) ▷ C ≫ ιStar ▷ C ≫ pairing C := by monoidal
    _ = ((A ◁ ι ≫ μ[A]) ▷ C ≫ A ◁ ι) ≫ pairing A := by
      rw [duality_braided ι ιStar, Category.assoc]
    _ = (A ◁ ι) ▷ C ≫ (μ[A] ▷ C ≫ A ◁ ι) ≫ pairing A := by monoidal
    _ = (A ◁ ι) ▷ C ≫ (A ⊗ A) ◁ ι ≫ μ[A] ▷ A ≫ μ[A] ≫ ε[A] := by
      rw [← whisker_exchange]; simp
    _ = 𝟙 _ ⊗≫ A ◁ (ι ▷ C ≫ A ◁ ι ≫ μ[A]) ≫ μ[A] ≫ ε[A] := by
      rw [MonObj.mul_assoc_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ μ[C] ≫ A ◁ ι ≫ pairing A := by
      rw [← tensorHom_def_assoc, ← IsMonHom.mul_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ μ[C] ≫ ιStar ▷ C) ≫ pairing C := by
      rw [← duality_braided ι ιStar]; monoidal
    _ = 𝟙 _ ⊗≫ ιStar ▷ (C ⊗ C) ≫ C ◁ μ[C] ≫ μ[C] ≫ ε[C] := by
      rw [whisker_exchange]; simp
    _ = _ := by
      rw [pairing, comp_whiskerRight, Category.assoc, MonObj.mul_assoc_assoc]; monoidal

/-- The two copairings correspond under adjointness. -/
theorem copairing_transfer : copairing A ≫ A ◁ ιStar = copairing C ≫ ι ▷ C := by
  calc _ = copairing A ≫ A ◁ ((ρ_ A).inv ≫ A ◁ copairing C ⊗≫
        (A ◁ ι ≫ pairing A) ▷ C ≫ (λ_ C).hom) := by
        rw [← duality_braided ι ιStar, ← eq_of_pairing C ιStar]
    _ = 𝟙 _ ⊗≫ (copairing A ▷ 𝟙_ V ≫ (A ⊗ A) ◁ (copairing C ≫ ι ▷ C)) ⊗≫
        A ◁ pairing A ▷ C ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (copairing C ≫ ι ▷ C) ⊗≫
        (copairing A ▷ A ⊗≫ A ◁ pairing A) ▷ C ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [zigzag_left]; monoidal

include ι in
/-- Gluing intervals on different boundary cycles of one component gives one cycle and one
handle. -/
theorem glue_differentCycles :
    ((A ◁ copairing A) ▷ A ⊗≫ ((μ[A] ≫ ιStar) ⊗ₘ (μ[A] ≫ ιStar)) ≫ μ[C] :
      (A ⊗ 𝟙_ V) ⊗ A ⟶ C) =
      (ρ_ A).hom ▷ A ≫ μ[A] ≫ ιStar ≫ (ρ_ C).inv ≫ C ◁ handle C ≫ μ[C] := by
  have hh : Δ[A] ≫ (ιStar ⊗ₘ ιStar) ≫ μ[C] = ιStar ≫ (ρ_ C).inv ≫ C ◁ handle C ≫ μ[C] := by
    calc _ = 𝟙 _ ⊗≫ A ◁ copairing A ⊗≫ ((μ[A] ▷ A ≫ A ◁ ιStar) ≫ ιStar ▷ C ≫ μ[C]) := by
          rw [comul_eq_copairing_right, tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (copairing A ≫ A ◁ ιStar) ⊗≫ μ[A] ▷ C ≫ ιStar ▷ C ≫ μ[C] := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ copairing C ⊗≫ (A ◁ ι ≫ μ[A] ≫ ιStar) ▷ C ≫ μ[C] := by
          rw [copairing_transfer ι ιStar]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ copairing C ≫ ιStar ▷ (C ⊗ C)) ≫ C ◁ μ[C] ≫ μ[C] := by
          rw [ιStar_linear ι ιStar, comp_whiskerRight, Category.assoc, MonObj.mul_assoc]
          monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [← hh]
  calc _ = 𝟙 _ ⊗≫ (A ◁ (copairing A ▷ A ⊗≫ A ◁ μ[A])) ⊗≫ μ[A] ▷ A ≫
        (ιStar ⊗ₘ ιStar) ≫ μ[C] := by
        rw [← tensorHom_comp_tensorHom, tensorHom_def' μ[A] μ[A]]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ Δ[A] ⊗≫ μ[A] ▷ A) ≫ (ιStar ⊗ₘ ιStar) ≫ μ[C] := by
      rw [comul_eq_copairing_left]; monoidal
    _ = _ := by
      rw [reassoc_of% (FrobeniusObj.mul_comul' A)]; monoidal

include ι in
/-- Gluing intervals on one boundary cycle cuts it into two cycles. -/
theorem glue_sameCycle :
    (A ◁ ((λ_ A).inv ≫ copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ A ◁ μ[A] ≫
      μ[A]) ≫ μ[A] ≫ ιStar) = (ιStar ⊗ₘ ιStar) ≫ μ[C] := by
  have hi : (λ_ A).inv ≫ copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ A ◁ μ[A] ≫
      μ[A] = ιStar ≫ ι := by
    rw [← IsKnowledgeable.cardy (A := A) (C := C) (ι := ι) (ιStar := ιStar)]
    calc _ = (λ_ A).inv ≫ (copairing A ≫ (β_ A A).hom) ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (β_ A A).hom ≫ A ◁ μ[A] ≫ μ[A] := by rw [copairing_braiding]
      _ = (λ_ A).inv ≫ copairing A ▷ A ≫ (α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom ≫
          μ[A] ▷ A ≫ μ[A] := by
        rw [BraidedCategory.braiding_tensor_right_hom, MonObj.mul_assoc]; monoidal
      _ = Δ[A] ≫ (β_ A A).hom ≫ μ[A] := by
        rw [← BraidedCategory.braiding_naturality_right_assoc, comul_eq_copairing_left]; monoidal
  rw [hi, whiskerLeft_comp, Category.assoc, ιStar_linear ι ιStar, whisker_exchange_assoc,
    ← tensorHom_def_assoc]

end Knowledgeable

end OpenClosedTFT.StateSum
