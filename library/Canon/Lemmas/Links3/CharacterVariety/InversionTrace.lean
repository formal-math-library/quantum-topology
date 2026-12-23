import Canon.Lemmas.Links3.CharacterVariety.RepresentationIdeal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Traces of words in two matrices of determinant one

The trace of a word in two matrices of determinant one does not change if both matrices are replaced
by their inverses. The commutator `A B - B A` of two `2 × 2` matrices intertwines each of the two
with its adjugate, so that this holds for generic matrices, where the commutator has a non-zero
determinant.
-/

namespace Published3.CharacterVariety

open Matrix MvPolynomial

/-- Two `2 × 2` matrices over a domain that are intertwined by a matrix of non-zero determinant have
the same trace. -/
theorem trace_eq_of_mul_eq_mul {R : Type*} [CommRing R] [IsDomain R]
    {C M N : Matrix (Fin 2) (Fin 2) R}
    (hC : C.det ≠ 0) (h : C * M = N * C) : M.trace = N.trace := by
  refine mul_left_cancel₀ hC ?_
  have h1 : C.adjugate * (C * M) = C.det • M := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h2 : (C.adjugate * (N * C)).trace = (C.det • N).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul]
  rw [← h, h1, trace_smul, trace_smul] at h2
  exact h2

/-- The commutator of the two generic matrices. -/
noncomputable def genericCommutator : Matrix (Fin 2) (Fin 2)
    (MvPolynomial (Bool × Fin 2 × Fin 2) ℤ) :=
  generatorMatrix ℤ 2 false * generatorMatrix ℤ 2 true -
    generatorMatrix ℤ 2 true * generatorMatrix ℤ 2 false

/-- The commutator of the two generic matrices has a non-zero determinant. -/
theorem det_genericCommutator_ne_zero : genericCommutator.det ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval fun x : Bool × Fin 2 × Fin 2 =>
    (cond x.1 !![0, 1; 0, 0] !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) x.2.1 x.2.2) h
  simp [genericCommutator, generatorMatrix, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The commutator of the two generic matrices intertwines a word in them with the word in which
every letter is inverted. -/
theorem genericCommutator_mul_wordMatrix (w : List (Bool × Bool)) :
    genericCommutator * wordMatrix ℤ 2 w =
      wordMatrix ℤ 2 (w.map fun x => (x.1, !x.2)) * genericCommutator := by
  have h : ∀ x : Bool × Bool, genericCommutator *
      (if x.2 then generatorMatrix ℤ 2 x.1 else (generatorMatrix ℤ 2 x.1).adjugate) =
        (if !x.2 then generatorMatrix ℤ 2 x.1 else (generatorMatrix ℤ 2 x.1).adjugate) *
          genericCommutator := by
    rintro ⟨s, b⟩
    ext1 i j
    cases s <;> cases b <;> fin_cases i <;> fin_cases j <;>
      simp [genericCommutator, generatorMatrix, adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  induction w with
  | nil => simp [wordMatrix]
  | cons x w ih =>
    have h1 : ∀ (x : Bool × Bool) w, wordMatrix ℤ 2 (x :: w) =
        (if x.2 then generatorMatrix ℤ 2 x.1 else (generatorMatrix ℤ 2 x.1).adjugate) *
          wordMatrix ℤ 2 w := fun x w => by rw [wordMatrix, List.map_cons, List.prod_cons,
            wordMatrix]
    rw [List.map_cons, h1, h1, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- The trace of a word in two matrices of determinant one does not change if both matrices are
replaced by their inverses. -/
theorem trace_lift_inv {B : Type*} [CommRing B] (a : Bool → SpecialLinearGroup (Fin 2) B)
    (g : FreeGroup Bool) :
    (FreeGroup.lift (fun s => (a s)⁻¹) g).1.trace = (FreeGroup.lift a g).1.trace := by
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  have h1 := congrArg (evalAt (k := ℤ) a) (trace_eq_of_mul_eq_mul det_genericCommutator_ne_zero
    (genericCommutator_mul_wordMatrix w))
  have h2 : ∀ w : List (Bool × Bool), evalAt (k := ℤ) a (wordMatrix ℤ 2 w).trace =
      (FreeGroup.lift a (FreeGroup.mk w)).1.trace := fun w => by
    rw [← map_evalAt_wordMatrix (k := ℤ) a w]
    simp [Matrix.trace]
  have h3 : FreeGroup.lift (fun s => (a s)⁻¹) (FreeGroup.mk w) =
      FreeGroup.lift a (FreeGroup.mk (w.map fun x => (x.1, !x.2))) := by
    rw [FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    cases h : x.2 <;> simp [h]
  rw [h2, h2, ← h3] at h1
  exact h1.symm

end Published3.CharacterVariety
