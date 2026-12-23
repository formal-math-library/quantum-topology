/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.Reduced
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Irreducible
import Mathlib.Data.List.Nodup

/-!
# The solutions of a quadratic word

A quadratic word is a product of commutators and squares of distinct generators
(`CharacterVariety.quadraticWord`).  The zeros of its equations
(`CharacterVariety.quadraticEquations`) are the families of matrices of determinant one at which the
word is the identity.

## Main definitions and results

* `FurtherNotions.SurfaceCharacters.letters f`: the letters of a factor.
* `FurtherNotions.SurfaceCharacters.IsSolution fs X`: the solutions.
* `FurtherNotions.SurfaceCharacters.isSolution_iff`: they are the zeros of the equations.
-/

open Matrix CharacterVariety MvPolynomial

namespace FurtherNotions.SurfaceCharacters

variable {α : Type*}

/-- The letters of a factor of a quadratic word. -/
def letters : QuadraticFactor α → List (α × Bool)
  | .comm a b => [(a, true), (b, true), (a, false), (b, false)]
  | .sq c => [(c, true), (c, true)]

/-- The letters of a factor are those of its word. -/
theorem mk_letters (f : QuadraticFactor α) : FreeGroup.mk (letters f) = f.word := by
  cases f <;> rfl

/-- The letters of a list of factors are those of its quadratic word. -/
theorem mk_flatMap_letters (fs : List (QuadraticFactor α)) :
    FreeGroup.mk (fs.flatMap letters) = quadraticWord fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have h1 : quadraticWord (f :: fs) = f.word * quadraticWord fs := by
      rw [quadraticWord, List.map_cons, List.prod_cons, quadraticWord]
    rw [h1, ← mk_letters, ← ih, List.flatMap_cons]
    rfl

/-- The letters of a factor are generators of its support. -/
theorem fst_mem_support {f : QuadraticFactor α} {p : α × Bool} (hp : p ∈ letters f) :
    p.1 ∈ f.support := by
  cases f with
  | comm a b =>
    simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [QuadraticFactor.support]
  | sq c =>
    simp only [letters, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
    subst hp
    simp [QuadraticFactor.support]

/-- The product of the matrices of the factors of a quadratic word at a family. -/
theorem map_eval_quadraticMatrix (X : α → Matrix (Fin 2) (Fin 2) ℂ)
    (fs : List (QuadraticFactor α)) :
    (quadraticMatrix ℂ fs).map (eval (coordinates X)) = listMatrix X (fs.flatMap letters) := by
  induction fs with
  | nil => simp [quadraticMatrix]
  | cons f fs ih =>
    have h1 : quadraticMatrix ℂ (f :: fs) = f.matrix ℂ * quadraticMatrix ℂ fs := by
      rw [quadraticMatrix, List.map_cons, List.prod_cons, quadraticMatrix]
    rw [h1, Matrix.map_mul, ih, List.flatMap_cons, listMatrix_append]
    congr 1
    cases f with
    | comm a b =>
      rw [QuadraticFactor.map_eval_matrix_comm]
      simp [letters, listMatrix_cons, mul_assoc]
    | sq c =>
      rw [QuadraticFactor.map_eval_matrix_sq]
      simp [letters, listMatrix_cons]

/-- A family of matrices of determinant one at which the quadratic word is the identity. -/
structure IsSolution (fs : List (QuadraticFactor α)) (X : α → Matrix (Fin 2) (Fin 2) ℂ) :
    Prop where
  /-- The determinants are one. -/
  det : ∀ c, (X c).det = 1
  /-- The relation holds. -/
  rel : listMatrix X (fs.flatMap letters) = 1

/-- The solutions are the zeros of the equations of the quadratic word. -/
theorem isSolution_iff {fs : List (QuadraticFactor α)} {X : α → Matrix (Fin 2) (Fin 2) ℂ} :
    IsSolution fs X ↔ ∀ i, eval (coordinates X) (quadraticEquations ℂ fs i) = 0 := by
  have hentry : ∀ i j, eval (coordinates X) ((quadraticMatrix ℂ fs - 1) i j) =
      (listMatrix X (fs.flatMap letters) - 1) i j := fun i j => by
    rw [← map_eval_quadraticMatrix, Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply]
    congr 1
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  constructor
  · rintro ⟨hdet, hrel⟩ (c | i)
    · simp [quadraticEquations, eval_coordinates_det, hdet]
    · fin_cases i <;> simp [quadraticEquations, hentry, hrel, -Matrix.sub_apply]
  · intro h
    have hdet : ∀ c, (X c).det = 1 := fun c => by
      have h1 := h (Sum.inl c)
      simpa [quadraticEquations, eval_coordinates_det, sub_eq_zero] using h1
    refine ⟨hdet, ?_⟩
    have h00 := (hentry 0 0).symm.trans (h (Sum.inr 0))
    have h01 := (hentry 0 1).symm.trans (h (Sum.inr 1))
    have h10 := (hentry 1 0).symm.trans (h (Sum.inr 2))
    rw [Matrix.sub_apply, one_apply_eq] at h00
    rw [Matrix.sub_apply] at h01 h10
    have h11 := det_listMatrix hdet (fs.flatMap letters)
    rw [det_fin_two] at h11
    have e00 : listMatrix X (fs.flatMap letters) 0 0 = 1 := by linear_combination h00
    have e01 : listMatrix X (fs.flatMap letters) 0 1 = 0 := by simpa using h01
    have e10 : listMatrix X (fs.flatMap letters) 1 0 = 0 := by simpa using h10
    rw [e00, e01, e10] at h11
    ext i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact e01
    · exact e10
    · simpa using h11

end FurtherNotions.SurfaceCharacters
