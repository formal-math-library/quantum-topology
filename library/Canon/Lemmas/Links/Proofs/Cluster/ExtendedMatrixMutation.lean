import Canon.Lemmas.Cluster.FiniteType.ChamberDescent

/-!
# Mutations of an exchange matrix with one coefficient row

An exchange matrix with one more row is a pair of a square matrix and a row in
`Cluster.FiniteType.rowList`, and a rectangular matrix in `Cluster.matrixMutation`. A list of
mutations does the same to both.

## Main definitions

* `Published.Links.ExtendedMatrixMutation.withRow`: the rectangular matrix of a square matrix and a
  row.

## Main results

* `Published.Links.ExtendedMatrixMutation.withRow_rowList`: the mutations along a list agree.
-/

open Cluster Cluster.FiniteType

namespace Published.Links.ExtendedMatrixMutation

variable {W : Type*}

/-- The square matrices with one more row are the matrices whose rows are named by `Option W`. The
row `none` is the additional one. -/
def withRow : Matrix W W ℤ × (W → ℤ) ≃ Matrix (Option W) W ℤ where
  toFun p := Matrix.of fun i => i.elim p.2 p.1
  invFun B := (B.submatrix some id, B none)
  left_inv _ := rfl
  right_inv B := by
    ext i j
    cases i <;> rfl

variable [DecidableEq W]

/-- A single mutation of an exchange matrix with one more row. -/
theorem withRow_rowStep (p : Matrix W W ℤ × (W → ℤ)) (k : W) :
    withRow (rowStep p k) = matrixMutation some (withRow p) k := by
  ext i j
  rcases i with _ | i
  · by_cases h : j = k
    · rw [matrixMutation_of_eq _ _ _ _ _ (.inr h)]
      exact if_pos h
    · rw [matrixMutation_of_ne _ _ _ _ _ (by simp) h]
      exact if_neg h
  · by_cases h : i = k ∨ j = k
    · rw [matrixMutation_of_eq _ _ _ _ _ (h.imp_left (congrArg some))]
      exact matrixMutation_of_eq id p.1 k i j h
    · rw [not_or] at h
      rw [matrixMutation_of_ne _ _ _ _ _ (by simpa using h.1) h.2]
      exact matrixMutation_of_ne id p.1 k i j h.1 h.2

/-- **Mutations of an exchange matrix with one coefficient row**: the mutations
`Cluster.FiniteType.rowList` along a list are the mutations `Cluster.matrixMutation` of the
rectangular matrix along this list, one after the other. -/
theorem withRow_rowList (p : Matrix W W ℤ × (W → ℤ)) (ks : List W) :
    withRow (rowList p ks) = ks.foldl (matrixMutation some) (withRow p) := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ← withRow_rowStep, ← ih]; rfl

end Published.Links.ExtendedMatrixMutation
