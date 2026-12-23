import Canon.Lemmas.LinkPoly.MortonCromwell.Contraction
import Canon.Lemmas.LinkPoly.MortonCromwell.Gauge

/-!
# Equations between matrices of tables from the checks

A check of the columns of two tables gives an equation between their matrices on pairs.
-/

namespace LinkPoly.MortonCromwell

open Sparse

variable {n : ℕ} {f g h : ℕ → List (ℕ × ℕ)}

/-- Four checks of a quarter of the columns each give all the columns. -/
theorem vec_eq_of_quarters {p d N q : ℕ} (hN : N = 4 * q)
    (h0 : checkCols p d f g 0 q = true) (h1 : checkCols p d f g q q = true)
    (h2 : checkCols p d f g (2 * q) q = true) (h3 : checkCols p d f g (3 * q) q = true) :
    ∀ j < N, ∀ k, vec p (f j) k = vec p (g j) k := by
  intro j hj
  rcases lt_or_ge j q with c0 | c0
  · exact of_checkCols h0 j (Nat.zero_le _) (by omega)
  rcases lt_or_ge j (2 * q) with c1 | c1
  · exact of_checkCols h1 j c0 (by omega)
  rcases lt_or_ge j (3 * q) with c2 | c2
  · exact of_checkCols h2 j c1 (by omega)
  · exact of_checkCols h3 j c2 (by omega)

/-- A matrix whose columns are those of a table is the matrix of the table. -/
theorem eq_colMatrix_of_col {X : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)}
    (hX : Col (pairMatrix X) f) (hfg : ∀ j < n * n, ∀ k, vec 101 (f j) k = vec 101 (g j) k) :
    X = colMatrix n g := by
  refine pairMatrix_injective (Matrix.ext fun i j => ?_)
  rw [hX i j, col_colMatrix n g i j, hfg j.val j.isLt]

/-- A checked product of two tables. -/
theorem colMatrix_mul_of_checked {d : ℕ}
    (hc : checkCols 101 d (fun j => app 101 (n * n) f (g j)) h 0 (n * n) = true) :
    colMatrix n f * colMatrix n g = colMatrix n h := by
  refine eq_colMatrix_of_col (f := fun j => app 101 (n * n) f (g j)) ?_
    fun j hj k => of_checkCols hc j (Nat.zero_le _) (by omega) k
  rw [pairMatrix_mul]
  exact col_mul_app (col_colMatrix n f) (col_colMatrix n g)

/-- The matrix of the table of the identity. -/
theorem colMatrix_one : colMatrix n (fun j => [(j, 1)]) = 1 := by
  refine pairMatrix_injective (Matrix.ext fun i j => ?_)
  rw [col_colMatrix n (fun j => [(j, 1)]) i j, ← col_one i j]
  simp only [pairMatrix, Matrix.submatrix_apply, Matrix.one_apply]
  exact (if_congr (Prod.swap_injective.eq_iff.trans finProdFinEquiv.symm.injective.eq_iff) rfl
    rfl).symm

/-- A checked equation between two products of tables. -/
theorem colMatrix_mul_eq_mul_of_checked {d : ℕ} {f' g' : ℕ → List (ℕ × ℕ)}
    (hc : checkCols 101 d (fun j => app 101 (n * n) f (g j))
      (fun j => app 101 (n * n) f' (g' j)) 0 (n * n) = true) :
    colMatrix n f * colMatrix n g = colMatrix n f' * colMatrix n g' := by
  refine pairMatrix_injective ?_
  rw [pairMatrix_mul, pairMatrix_mul]
  exact Col.eq (col_mul_app (col_colMatrix n f) (col_colMatrix n g))
    (col_mul_app (col_colMatrix n f') (col_colMatrix n g')) hc

/-- **The closed middle piece from the tables.** -/
theorem closeThird_of_checked [NeZero n] [NeZero (n * n)] {μ : Fin n → ZMod 101} {μ' : ℕ → ℕ}
    (hμ : ∀ x : Fin n, μ x = μ' x) {s s' sq sq' pre cl : ℕ → List (ℕ × ℕ)}
    (hsq : colMatrix n s * colMatrix n s = colMatrix n sq)
    (hsq' : colMatrix n s' * colMatrix n s' = colMatrix n sq')
    (hpre : ∀ j < n * n, ∀ k, vec 101 (preCloseCol n μ' sq' s' j) k = vec 101 (pre j) k)
    (hcl : ∀ j < n * n, ∀ k, vec 101 (closeWithCol n sq pre j) k = vec 101 (cl j) k) :
    closeThird μ (YangBaxter.wordMatrix (colMatrix n s) (colMatrix n s') 3 middleWord) =
      colMatrix n cl := by
  rw [closeThird_middleWord, hsq, hsq', eq_colMatrix_of_col (col_preClose hμ sq' s') hpre,
    eq_colMatrix_of_col (col_closeWith sq pre) hcl]

end LinkPoly.MortonCromwell
