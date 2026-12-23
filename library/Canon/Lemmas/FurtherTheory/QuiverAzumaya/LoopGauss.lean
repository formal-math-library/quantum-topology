/-
The triangular factors of a matrix of a loop.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Corner
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Gauss

/-!
# The triangular factors of a reflection matrix

Let `φ = U L` with an upper triangular matrix `U` and a lower unitriangular matrix `L`.  If `φ`
intertwines two block triangular matrices made of a matrix `P` and of R-matrices, then so does
`L⁻¹` with a power of the diagonal of `U`.  For a reflection matrix this factor is exchanged.
-/

noncomputable section

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {n : ℕ}
  {φ U U' L L' P : Matrix (Fin n) (Fin n) B} {X Y : Matrix (Fin n × Fin n) (Fin n × Fin n) B}

/-- The lower triangular factor of a matrix, corrected by a power of the diagonal. -/
def lowerFactor (U L' : Matrix (Fin n) (Fin n) B) (s : ℕ) : Matrix (Fin n) (Fin n) B :=
  L' * Matrix.diagonal fun i => U i i ^ s

namespace IsUpperLower

variable (h : IsUpperLower φ U U' L L') (hX : X.BlockTriangular fun x => OrderDual.toDual x.1)
  (hY : Y.BlockTriangular fun x => x.1) (e : legOne φ n * X = Y * legOne φ n)
  {w : Fin n → Fin n → Fin n → kˣ}
  (hX' : ∀ a i j, X (a, i) (a, j) = (w a i j : k) • P i j)
  (hY' : ∀ a i j, Y (a, i) (a, j) = (((w a i j)⁻¹ : kˣ) : k) • P i j)
include h hX hY e hX'

/-- The factors make the slices of the two matrices diagonal. -/
theorem slice_eq_diagonal (i j : Fin n) :
    L * X.submatrix (·, i) (·, j) * L' = Matrix.diagonal (fun a => (w a i j : k) • P i j) ∧
      U' * Y.submatrix (·, i) (·, j) * U = Matrix.diagonal fun a => (w a i j : k) • P i j := by
  have e' : φ * X.submatrix (·, i) (·, j) = Y.submatrix (·, i) (·, j) * φ := by
    ext a b
    have := congrFun (congrFun e (a, i)) (b, j)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_one_apply] at this
    simpa [Matrix.mul_apply] using this
  have := h.conj_eq_diagonal (X := X.submatrix (·, i) (·, j)) (Y := Y.submatrix (·, i) (·, j))
    (fun a b hab => hX hab) (fun a b hab => hY hab) e'
  simpa only [submatrix_apply, hX'] using this

include hY'

/-- The diagonal of the upper factor crosses the matrix by scalars. -/
theorem diagonal_cross (a i j : Fin n) :
    U a a * P i j = (((w a i j)⁻¹ ^ 2 : kˣ) : k) • (P i j * U a a) := by
  have e' := congrArg (U * ·) (h.slice_eq_diagonal hX hY e hX' i j).2
  simp only [← Matrix.mul_assoc, h.mul_upper', Matrix.one_mul] at e'
  have e'' := congrFun (congrFun e' a) a
  rw [mul_apply_self_of_upper (M := Y.submatrix (·, i) (·, j)) (fun a b hab => hY hab) h.upper,
    Matrix.mul_diagonal, submatrix_apply, hY', smul_mul_assoc, mul_smul_comm] at e''
  rw [sq, Units.val_mul, mul_smul, e'', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul]

/-- **The corrected lower factor moves across the matrix.** -/
theorem lowerFactor_cross {s : ℕ} (hw : ∀ a i j, w a i j ^ (2 * s + 1) = 1) :
    legOne (lowerFactor U L' s) n * legTwo n P = X * legOne (lowerFactor U L' s) n := by
  have key : ∀ a i j, U a a ^ s * P i j = (w a i j : k) • (P i j * U a a ^ s) := fun a i j => by
    rw [pow_mul_of_smul (h.diagonal_cross hX hY e hX' hY' a i j), ← Units.val_pow_eq_pow_val,
      ← pow_mul, inv_pow]
    congr 2
    rw [inv_eq_iff_mul_eq_one, ← pow_succ, hw]
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_
  have e' := congrArg (L' * ·) (h.slice_eq_diagonal hX hY e hX' i j).1
  simp only [← Matrix.mul_assoc, h.lower'_mul, Matrix.one_mul] at e'
  have e'' : lowerFactor U L' s * Matrix.diagonal (fun _ => P i j) =
      X.submatrix (·, i) (·, j) * lowerFactor U L' s := by
    rw [lowerFactor, ← Matrix.mul_assoc, e', Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    funext a
    rw [key, smul_mul_assoc]
  have := congrFun (congrFun e'' a) b
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
  rw [legOne_mul_legTwo_apply, this, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_one_apply]
  simp

end IsUpperLower

section Blocks

/-- The diagonal blocks of a product of block triangular matrices. -/
theorem submatrix_mul_of_blockTriangular {α : Type*} [LinearOrder α] {f : Fin n → α}
    (hf : Function.Injective f) (hX : X.BlockTriangular fun x => f x.1)
    (hY : Y.BlockTriangular fun x => f x.1) (a : Fin n) :
    (X * Y).submatrix (a, ·) (a, ·) = X.submatrix (a, ·) (a, ·) * Y.submatrix (a, ·) (a, ·) := by
  refine submatrix_mul_of_forall (Prod.mk_right_injective a) fun i j z hz => ?_
  have hza : z.1 ≠ a := fun h => hz ⟨z.2, by rw [← h]⟩
  rcases lt_or_gt_of_ne (hf.ne hza) with h | h
  · rw [hX h, zero_mul]
  · rw [hY h, mul_zero]

/-- The entry of the R-matrix at a pair of indices on the diagonal. -/
def indexWeight (q : kˣ) (a i : Fin n) : kˣ := if a = i then q else 1

omit [Ring B] [Algebra k B] in
/-- The powers of a weight. -/
theorem indexWeight_pow {m : ℕ} (hq : q ^ m = 1) (a i : Fin n) : indexWeight q a i ^ m = 1 := by
  unfold indexWeight
  split_ifs <;> simp [hq]

omit [Ring B] [Algebra k B] in
/-- The weight for the inverse parameter. -/
theorem indexWeight_inv (q : kˣ) (a i : Fin n) : indexWeight q⁻¹ a i = (indexWeight q a i)⁻¹ := by
  unfold indexWeight
  split_ifs <;> simp

/-- The diagonal blocks of the R-matrix. -/
theorem rMat_submatrix (q : kˣ) (a : Fin n) : (rMat q n : Matrix _ _ B).submatrix (a, ·) (a, ·) =
    Matrix.diagonal fun i => algebraMap k B (indexWeight q a i) := by
  ext i j
  change algebraMap k B (glRMatrix q n (a, i) (a, j)) = _
  rw [glRMatrix_apply_eq, Matrix.diagonal_apply, indexWeight]
  simp only [glRDiag, glROff, Prod.swap, Prod.mk.injEq, apply_ite Units.val, Units.val_one]
  grind

/-- The diagonal blocks of the flipped R-matrix. -/
theorem rMat21_submatrix (q : kˣ) (a : Fin n) :
    (rMat21 q n : Matrix _ _ B).submatrix (a, ·) (a, ·) =
      Matrix.diagonal fun i => algebraMap k B (indexWeight q a i) := by
  ext i j
  change algebraMap k B (glRMatrix q n (i, a) (j, a)) = _
  rw [glRMatrix_apply_eq, Matrix.diagonal_apply, indexWeight]
  simp only [glRDiag, glROff, Prod.swap, Prod.mk.injEq, apply_ite Units.val, Units.val_one]
  grind

omit [Algebra k B] in
/-- The diagonal blocks of a matrix on the second leg. -/
theorem legTwo_submatrix (a : Fin n) : (legTwo n P).submatrix (a, ·) (a, ·) = P :=
  Matrix.ext fun _ _ => (one_kronecker_apply P _ _).trans (if_pos rfl)

omit [Algebra k B] in
/-- A matrix on the second leg is block triangular in the first leg. -/
theorem blockTriangular_legTwo {α : Type*} [LinearOrder α] (f : Fin n → α) :
    (legTwo n P).BlockTriangular fun x => f x.1 := fun x y hxy =>
  (one_kronecker_apply P x y).trans (if_neg fun h => hxy.ne (congrArg f h.symm))

/-- The flipped R-matrix is upper triangular in the first leg. -/
theorem blockTriangular_rMat21 (q : kˣ) :
    (rMat21 q n : Matrix _ _ B).BlockTriangular fun x => x.1 := fun x y hxy =>
  (isSkewTriangular_rMat q).snd (i := x.swap) (j := y.swap) hxy

variable (q P) in
/-- The diagonal blocks of a matrix that is multiplied with the R-matrix on the left. -/
theorem rMat_mul_legTwo_apply (a i j : Fin n) :
    (rMat q n * legTwo n P : Matrix (Fin n × Fin n) (Fin n × Fin n) B) (a, i) (a, j) =
      (indexWeight q a i : k) • P i j := by
  have e := submatrix_mul_of_blockTriangular OrderDual.toDual.injective
    (isSkewTriangular_rMat q).fst (blockTriangular_legTwo (P := P) OrderDual.toDual) a
  rw [rMat_submatrix, legTwo_submatrix] at e
  exact (congrFun (congrFun e i) j).trans (by rw [Matrix.diagonal_mul, Algebra.smul_def])

variable (q P) in
/-- The diagonal blocks of a matrix that is multiplied with the flipped R-matrix on the left. -/
theorem rMat21_mul_legTwo_apply (a i j : Fin n) :
    (rMat21 q n * legTwo n P : Matrix (Fin n × Fin n) (Fin n × Fin n) B) (a, i) (a, j) =
      (indexWeight q a i : k) • P i j := by
  have e := submatrix_mul_of_blockTriangular Function.injective_id
    (blockTriangular_rMat21 q) (blockTriangular_legTwo (P := P) id) a
  rw [rMat21_submatrix, legTwo_submatrix] at e
  exact (congrFun (congrFun e i) j).trans (by rw [Matrix.diagonal_mul, Algebra.smul_def])

/-- The diagonal blocks of a conjugate by R-matrices. -/
theorem rMat_conj_apply (a i j : Fin n) :
    (rMat q n * legTwo n P * rMat q⁻¹ n : Matrix (Fin n × Fin n) (Fin n × Fin n) B) (a, i) (a, j) =
      ((indexWeight q a i * (indexWeight q a j)⁻¹ : kˣ) : k) • P i j := by
  have e := submatrix_mul_of_blockTriangular OrderDual.toDual.injective
    ((isSkewTriangular_rMat q).fst.mul (blockTriangular_legTwo (P := P) OrderDual.toDual))
    (isSkewTriangular_rMat q⁻¹).fst a
  rw [rMat_submatrix] at e
  refine (congrFun (congrFun e i) j).trans ?_
  rw [Matrix.mul_diagonal, submatrix_apply, rMat_mul_legTwo_apply q P a i j, indexWeight_inv,
    ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm, Units.val_mul]

/-- The diagonal blocks of a conjugate by flipped R-matrices. -/
theorem rMat21_conj_apply (a i j : Fin n) :
    (rMat21 q n * legTwo n P * rMat21 q⁻¹ n : Matrix (Fin n × Fin n) (Fin n × Fin n) B)
      (a, i) (a, j) = ((indexWeight q a i * (indexWeight q a j)⁻¹ : kˣ) : k) • P i j := by
  have e := submatrix_mul_of_blockTriangular Function.injective_id
    ((blockTriangular_rMat21 q).mul (blockTriangular_legTwo (P := P) id))
    (blockTriangular_rMat21 q⁻¹) a
  rw [rMat21_submatrix] at e
  refine (congrFun (congrFun e i) j).trans ?_
  rw [Matrix.mul_diagonal, submatrix_apply, rMat21_mul_legTwo_apply q P a i j, indexWeight_inv,
    ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm, Units.val_mul]

end Blocks

section Reflection

variable (h : IsUpperLower φ U U' L L') {s : ℕ} (hq : q ^ (2 * s + 1) = 1)
include h hq

/-- **The corrected lower factor moves across a row.** -/
theorem lowerFactor_cross_row (e : rMat21 q n * legOne φ n * rMat q n * legTwo n P =
    legTwo n P * legOne φ n) :
    legOne (lowerFactor U L' s) n * legTwo n P =
      rMat q n * legTwo n P * legOne (lowerFactor U L' s) n := by
  refine h.lowerFactor_cross (Y := rMat21 q⁻¹ n * legTwo n P)
    ((isSkewTriangular_rMat q).fst.mul (blockTriangular_legTwo _))
    ((blockTriangular_rMat21 q⁻¹).mul (blockTriangular_legTwo id)) ?_
    (fun a i j => rMat_mul_legTwo_apply q P a i j)
    (fun a i j => by rw [← indexWeight_inv, rMat21_mul_legTwo_apply])
    fun a i j => indexWeight_pow hq a i
  rw [Matrix.mul_assoc, ← e]
  simp only [← Matrix.mul_assoc, rMat21_inv_mul, Matrix.one_mul]

omit h hq in
/-- A reflection matrix intertwines the conjugates of its copy on the other leg. -/
theorem legOne_mul_conj (hφ : IsReflection q φ) :
    legOne φ n * (rMat q n * legTwo n φ * rMat q⁻¹ n) =
      rMat21 q⁻¹ n * legTwo n φ * rMat21 q⁻¹⁻¹ n * legOne φ n := by
  have e := congrArg (fun Z => rMat21 q⁻¹ n * Z * rMat q⁻¹ n) hφ
  simp only [Matrix.mul_assoc, rMat_mul_inv, Matrix.mul_one] at e
  rw [← Matrix.mul_assoc, rMat21_inv_mul, Matrix.one_mul] at e
  rw [inv_inv]
  simpa only [Matrix.mul_assoc] using e

/-- **The corrected lower factor moves across the matrix itself.** -/
theorem lowerFactor_cross_self (hφ : IsReflection q φ) :
    legOne (lowerFactor U L' s) n * legTwo n φ =
      rMat q n * legTwo n φ * rMat q⁻¹ n * legOne (lowerFactor U L' s) n := by
  refine h.lowerFactor_cross (((isSkewTriangular_rMat q).fst.mul (blockTriangular_legTwo _)).mul
      (isSkewTriangular_rMat q⁻¹).fst) (((blockTriangular_rMat21 q⁻¹).mul
      (blockTriangular_legTwo id)).mul (blockTriangular_rMat21 q⁻¹⁻¹)) (legOne_mul_conj hφ)
    (fun a i j => rMat_conj_apply a i j) (fun a i j => ?_) fun a i j => ?_
  · rw [rMat21_conj_apply, indexWeight_inv, indexWeight_inv, mul_inv, inv_inv]
  · rw [mul_pow, inv_pow, indexWeight_pow hq, indexWeight_pow hq, inv_one, one_mul]

omit hq in
/-- The diagonal of the upper factor crosses by scalars what the matrix moves past the braiding. -/
theorem diagonal_cross_of_conj (e : legOne φ n * (rMat q n * legTwo n P * rMat q⁻¹ n) =
      rMat21 q⁻¹ n * legTwo n P * rMat21 q⁻¹⁻¹ n * legOne φ n) (a i j : Fin n) :
    U a a * P i j =
      (((indexWeight q a i * (indexWeight q a j)⁻¹)⁻¹ ^ 2 : kˣ) : k) • (P i j * U a a) :=
  h.diagonal_cross (((isSkewTriangular_rMat q).fst.mul (blockTriangular_legTwo _)).mul
    (isSkewTriangular_rMat q⁻¹).fst) (((blockTriangular_rMat21 q⁻¹).mul
    (blockTriangular_legTwo id)).mul (blockTriangular_rMat21 q⁻¹⁻¹)) e
    (w := fun a i j => indexWeight q a i * (indexWeight q a j)⁻¹)
    (fun a i j => rMat_conj_apply a i j) (fun a i j => by
      rw [rMat21_conj_apply, indexWeight_inv, indexWeight_inv, mul_inv, inv_inv]) a i j

omit hq in
/-- What crosses a matrix by the weights of an index commutes with the diagonal of its upper
factor. -/
theorem commute_diagonal_of_cross {y : B} {a : Fin n} (hc : ∀ i j, y * φ i j =
      (((indexWeight q a i * (indexWeight q a j)⁻¹)⁻¹ ^ 2 : kˣ) : k) • (φ i j * y)) (b : Fin n) :
    Commute y (U b b) := by
  set Z : Matrix (Fin n) (Fin n) B := Matrix.diagonal fun i =>
    ((indexWeight q a i ^ 2 : kˣ) : k) • y with hZ
  have e : φ * Z = Z * φ := by
    ext i j
    rw [hZ, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_mul_assoc, hc, smul_smul, mul_smul_comm,
      ← Units.val_mul]
    congr 2
    rw [inv_pow, mul_pow, inv_pow, _root_.mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel,
      mul_one]
  have e' := congrArg (U * ·) (h.conj_eq_diagonal (Matrix.blockTriangular_diagonal _)
    (Matrix.blockTriangular_diagonal _) e).2
  simp only [← Matrix.mul_assoc, h.mul_upper', Matrix.one_mul] at e'
  have f := congrFun (congrFun e' b) b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, smul_mul_assoc,
    mul_smul_comm] at f
  exact smul_right_injective B (Units.ne_zero _) f

omit hq in
/-- The diagonal entries of the upper factor commute. -/
theorem commute_diagonal_self (hφ : IsReflection q φ) (a b : Fin n) : Commute (U a a) (U b b) :=
  commute_diagonal_of_cross h (diagonal_cross_of_conj h (legOne_mul_conj hφ) a) b

omit [Algebra k B] hq in
/-- The inverse of the corrected lower factor. -/
theorem lowerFactor_mul_inv (s : ℕ) :
    (Matrix.diagonal (fun i => U i i ^ s) * Matrix.diagonal fun i => U' i i ^ s) = 1 ∧
      (Matrix.diagonal (fun i => U' i i ^ s) * Matrix.diagonal fun i => U i i ^ s) = 1 := by
  have e : ∀ i, U i i * U' i i = 1 := fun i => by
    rw [← mul_apply_self_of_upper h.upper h.upper', h.mul_upper', Matrix.one_apply_eq]
  have e' : ∀ i, U' i i * U i i = 1 := fun i => by
    rw [← mul_apply_self_of_upper h.upper' h.upper, h.upper'_mul, Matrix.one_apply_eq]
  have hc : ∀ i, Commute (U i i) (U' i i) := fun i => (e i).trans (e' i).symm
  simp only [Matrix.diagonal_mul_diagonal, ← (hc _).mul_pow, ← (hc _).symm.mul_pow, e, e', one_pow,
    Matrix.diagonal_one, and_self]

/-- **The corrected lower factor is exchanged by the R-matrix.** -/
theorem exch_lowerFactor (hφ : IsReflection q φ) :
    Exch (rMat q n) (rMat q⁻¹ n) (lowerFactor U L' s) (Matrix.diagonal (fun i => U' i i ^ s) * L)
      (lowerFactor U L' s) (Matrix.diagonal (fun i => U' i i ^ s) * L) := by
  obtain ⟨e, e'⟩ := lowerFactor_mul_inv h s
  have h₁ : lowerFactor U L' s * (Matrix.diagonal (fun i => U' i i ^ s) * L) = 1 := by
    rw [lowerFactor, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), e, Matrix.one_mul,
      h.lower'_mul]
  have h₂ : Matrix.diagonal (fun i => U' i i ^ s) * L * lowerFactor U L' s = 1 := by
    rw [lowerFactor, Matrix.mul_assoc, ← Matrix.mul_assoc L, h.mul_lower', Matrix.one_mul, e']
  have hφ' : U * Matrix.diagonal (fun i => U i i ^ s) *
      (Matrix.diagonal (fun i => U' i i ^ s) * L) = φ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), e, Matrix.one_mul, ← h.eq_mul]
  refine ⟨?_, rMat_mul_inv q n, rMat_inv_mul q n, h₁, h₂, h₁, h₂⟩
  refine rMat_exchange_of_triangular (V := U * Matrix.diagonal fun i => U i i ^ s)
    (V' := Matrix.diagonal (fun i => U' i i ^ s) * U')
    (h.lower'.mul (Matrix.blockTriangular_diagonal _))
    ((Matrix.blockTriangular_diagonal _).mul h.lower)
    (h.upper.mul (Matrix.blockTriangular_diagonal _))
    ((Matrix.blockTriangular_diagonal _).mul h.upper') h₁ h₂ ?_
    (hφ' ▸ lowerFactor_cross_self h hq hφ) fun i j => ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U', h.upper'_mul, Matrix.one_mul, e']
  · have hc := commute_diagonal_self h hφ i j
    rw [lowerFactor, Matrix.mul_diagonal, Matrix.mul_diagonal, h.apply_self', one_mul]
    exact (hc.mul_left (hc.pow_left s)).pow_right s

end Reflection

end FurtherTheory.QuiverAzumaya

end
