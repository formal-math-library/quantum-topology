import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bordered symmetric matrices

Bordering a symmetric matrix `A` by a vector `v` and a number `a` gives a determinant linear in
`a` with slope `det A`.  If `det A` does not divide the constant term for some `v`, two
neighbouring borders have smaller determinants which add up to `|det A|`.  If it does for every
`v` and `det A` is no unit, then after bordering by `0` and `2` there are two neighbouring borders
of determinant `± det A` for which a further vector is of the first kind.  So a property which
passes from two such neighbours to the matrix holds for all non-singular symmetric matrices once
it holds for the unimodular ones.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.UpperBound.det_bordered_mul`: the determinant of a bordered
  matrix. -/

open Matrix

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.UpperBound

variable {m : ℕ}

/-- The symmetric matrix `A` bordered by the vector `v` and the number `a`, last. -/
def bordered (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of (Fin.snoc (fun i => Fin.snoc (A i) (v i)) (Fin.snoc v a))

@[simp]
theorem bordered_castSucc_castSucc (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ)
    (i j : Fin m) : bordered A v a i.castSucc j.castSucc = A i j := by
  simp [bordered]

@[simp]
theorem bordered_castSucc_last (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ)
    (i : Fin m) : bordered A v a i.castSucc (Fin.last m) = v i := by
  simp [bordered]

@[simp]
theorem bordered_last_castSucc (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ)
    (j : Fin m) : bordered A v a (Fin.last m) j.castSucc = v j := by
  simp [bordered]

@[simp]
theorem bordered_last_last (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ) :
    bordered A v a (Fin.last m) (Fin.last m) = a := by
  simp [bordered]

/-- **The determinant of a bordered matrix.**  If `A u = s v` then `s` times the determinant is
`det A * (s a - v u)`. -/
theorem det_bordered_mul {A : Matrix (Fin m) (Fin m) ℤ} {v u : Fin m → ℤ} {s : ℤ}
    (h : A *ᵥ u = s • v) (a : ℤ) :
    s * (bordered A v a).det = A.det * (s * a - v ⬝ᵥ u) := by
  let e : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := finSumFinEquiv.symm
  have hB : (bordered A v a).submatrix e.symm e.symm = fromBlocks A
      (Matrix.of fun i _ => v i) (Matrix.of fun _ j => v j) (Matrix.of fun _ _ => a) := by
    have hl : ∀ i, (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin 1)) = i.castSucc := fun _ => rfl
    have hr : ∀ k, (finSumFinEquiv (Sum.inr k : Fin m ⊕ Fin 1)) = Fin.last m := fun k => by
      ext; simp
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [e, hl, hr]
  have hprod : fromBlocks A (Matrix.of fun i (_ : Fin 1) => v i)
      (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun (_ _ : Fin 1) => a) *
      fromBlocks 1 (Matrix.of fun i (_ : Fin 1) => -u i) 0 (Matrix.of fun _ _ => s) =
      fromBlocks A 0 (Matrix.of fun _ j => v j) (Matrix.of fun _ _ => s * a - v ⬝ᵥ u) := by
    rw [fromBlocks_multiply]
    have hrow : ∀ i, ∑ j, A i j * u j = s * v i := fun i => congrFun h i
    congr 1
    · simp
    · ext i k
      simp [Matrix.mul_apply, hrow i, mul_comm s]
    · simp
    · ext i k
      simp [Matrix.mul_apply, dotProduct]
      ring
  have := congrArg Matrix.det hprod
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, ← hB,
    det_submatrix_equiv_self, det_fin_one, det_fin_one] at this
  simp only [Matrix.of_apply] at this
  rw [← this, mul_comm]

end FurtherProofs.DInvariant.FloerTheory.UpperBound

end
