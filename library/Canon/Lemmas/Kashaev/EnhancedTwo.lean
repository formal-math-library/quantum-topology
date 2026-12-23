import Canon.Lemmas.Kashaev.KinkTwo
import Canon.Lemmas.YangBaxter.MatrixOperator

/-!
# Enhanced Yang–Baxter operators with Kashaev's matrices for `N = 2`

For `N = 2` Kashaev's R-matrix has integer entries, `μ_K` is `-i` times the transposition of
`e₀` and `e₁`, and the axioms of an enhanced Yang–Baxter operator for these two matrices are
checked by evaluation.  The partial traces of `R_K (1 ⊗ μ_K)` and of its inverse are `-i` and
`i`, so the scalars `a`, `b` of an enhanced Yang–Baxter operator with these matrices satisfy
`a b = -i` and `a⁻¹ b = i`, and every such pair of scalars occurs.  The operators live on a
complex vector space with a basis `e₀`, `e₁`, in which the matrices are read.

## Main definitions

* `Kashaev.EnhancedTwo.operatorOfInt`: the enhanced Yang–Baxter operator with an integer matrix
  of `R` and the matrix `μ_K`, from identities between integer matrices.
* `Kashaev.EnhancedTwo.operator`: the enhanced Yang–Baxter operator with the matrices `R_K`,
  `μ_K` and given scalars `a`, `b` with `a b = -i` and `a⁻¹ b = i`.
* `Kashaev.EnhancedTwo.operatorTranspose`: the enhanced Yang–Baxter operator with the transpose
  of `R_K`, the matrix `μ_K` and the scalars `-i`, `1`.

## Main results

* `Kashaev.EnhancedTwo.a_mul_b`, `Kashaev.EnhancedTwo.a_inv_mul_b`: the two products of the
  scalars of an enhanced Yang–Baxter operator with the matrices `R_K` and `μ_K`.
-/

namespace Kashaev

namespace EnhancedTwo

open Complex YangBaxter

open scoped Kronecker

/-- Kashaev's R-matrix for `N = 2` has integer entries. -/
theorem rMatrix_eq_map : rMatrix 2 = rTwo.map (Int.castRingHom ℂ) := by
  have h : s 2 ^ 2 = -1 := by rw [KinkTwo.s_eq, I_sq]
  ext ⟨c, d⟩ ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [rMatrix, rEntry, res, pochhammer, h, rTwo] <;> norm_num

/-- For `N = 2` the matrix `μ_K` is `-i` times the permutation matrix of the transposition. -/
theorem mu_eq_smul : mu 2 = (-I) • shiftTwo.map (Int.castRingHom ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [KinkTwo.mu_apply, shiftTwo]

/-- The integer matrix `rTwoInv` is a right inverse of Kashaev's R-matrix for `N = 2`. -/
theorem rMatrix_mul_rTwoInv : rMatrix 2 * rTwoInv.map (Int.castRingHom ℂ) = 1 := by
  rw [rMatrix_eq_map, ← Matrix.map_mul, rTwo_mul_rTwoInv]
  simp

/-- The integer matrix `rTwoInv` is a left inverse of Kashaev's R-matrix for `N = 2`. -/
theorem rTwoInv_mul_rMatrix : rTwoInv.map (Int.castRingHom ℂ) * rMatrix 2 = 1 :=
  mul_eq_one_comm.mp rMatrix_mul_rTwoInv

/-- The inverse of Kashaev's R-matrix for `N = 2` has integer entries. -/
theorem rMatrix_inv : (rMatrix 2)⁻¹ = rTwoInv.map (Int.castRingHom ℂ) :=
  Matrix.inv_eq_right_inv rMatrix_mul_rTwoInv

/-- For `N = 2` the matrix `-μ_K` is inverse to `μ_K`. -/
theorem mu_mul_neg_mu : mu 2 * -mu 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, KinkTwo.mu_apply]

/-- The transposition matrix commutes with `rTwo` on both factors. -/
theorem rTwo_mul_kronecker :
    rTwo * (shiftTwo ⊗ₖ shiftTwo) = (shiftTwo ⊗ₖ shiftTwo) * rTwo := by
  decide

/-- An integer matrix on the tensor square that commutes with the transposition on both factors
commutes, over `ℂ`, with `μ_K ⊗ μ_K` for `N = 2`. -/
theorem map_mul_kronecker {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ}
    (hA : A * (shiftTwo ⊗ₖ shiftTwo) = (shiftTwo ⊗ₖ shiftTwo) * A) :
    A.map (Int.castRingHom ℂ) * (mu 2 ⊗ₖ mu 2) = (mu 2 ⊗ₖ mu 2) * A.map (Int.castRingHom ℂ) := by
  have h := congrArg (fun X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ =>
    X.map (Int.castRingHom ℂ)) hA
  simp only [Matrix.map_mul] at h
  have hk : (shiftTwo ⊗ₖ shiftTwo).map (Int.castRingHom ℂ) =
      shiftTwo.map (Int.castRingHom ℂ) ⊗ₖ shiftTwo.map (Int.castRingHom ℂ) := by
    ext ⟨c, d⟩ ⟨a, b⟩
    simp [Matrix.kroneckerMap_apply]
  rw [hk] at h
  rw [mu_eq_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_smul,
    Matrix.smul_mul, h]

/-- Kashaev's R-matrix for `N = 2` commutes with `μ_K ⊗ μ_K`. -/
theorem rMatrix_mul_kronecker : rMatrix 2 * (mu 2 ⊗ₖ mu 2) = (mu 2 ⊗ₖ mu 2) * rMatrix 2 := by
  rw [rMatrix_eq_map]
  exact map_mul_kronecker rTwo_mul_kronecker

/-- The partial trace of `R_K (1 ⊗ μ_K)` over the second factor is `-i`, for `N = 2`. -/
theorem sum_rMatrix_mul_mu (i k : Fin 2) :
    ∑ x, ∑ y, rMatrix 2 (i, x) (k, y) * mu 2 y x = if i = k then -I else 0 := by
  rw [rMatrix_eq_map]
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two, KinkTwo.mu_apply, rTwo]

/-- The partial trace of `R_K⁻¹ (1 ⊗ μ_K)` over the second factor is `i`, for `N = 2`. -/
theorem sum_rTwoInv_mul_mu (i k : Fin 2) :
    ∑ x, ∑ y, rTwoInv.map (Int.castRingHom ℂ) (i, x) (k, y) * mu 2 y x =
      if i = k then I else 0 := by
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two, KinkTwo.mu_apply, rTwoInv]

section Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (e : Module.Basis (Fin 2) ℂ V)

/-- The enhanced Yang–Baxter operator on a space with basis `e₀`, `e₁` whose `R` has the integer
matrix `A`, whose `μ` has the matrix `μ_K` for `N = 2`, and with scalars `a` and `b`, from
identities between integer matrices that are checked by evaluation: `A'` is inverse to `A`, the
words `σ₀ σ₁ σ₀` and `σ₁ σ₀ σ₁` have the same matrix, and `A` commutes with the transposition
on both factors. -/
noncomputable def operatorOfInt (A A' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) (a b : ℂˣ)
    (hA : A * A' = 1)
    (hbraid : wordMatrix A A' 3 [(0, true), (1, true), (0, true)] =
      wordMatrix A A' 3 [(1, true), (0, true), (1, true)])
    (hcomm : A * (shiftTwo ⊗ₖ shiftTwo) = (shiftTwo ⊗ₖ shiftTwo) * A)
    (htr : ∀ i k, ∑ x, ∑ y, A.map (Int.castRingHom ℂ) (i, x) (k, y) * mu 2 y x =
      if i = k then (a : ℂ) * (b : ℂ) else 0)
    (htr' : ∀ i k, ∑ x, ∑ y, A'.map (Int.castRingHom ℂ) (i, x) (k, y) * mu 2 y x =
      if i = k then (a : ℂ)⁻¹ * (b : ℂ) else 0) :
    EnhancedYangBaxterOperator V :=
  EnhancedYangBaxterOperator.ofMatrix e (A.map (Int.castRingHom ℂ))
    (A'.map (Int.castRingHom ℂ)) (mu 2) (-mu 2) a b
    (by rw [← Matrix.map_mul, hA]; simp)
    (by rw [← Matrix.map_mul, mul_eq_one_comm.mp hA]; simp)
    mu_mul_neg_mu (mul_eq_one_comm.mp mu_mul_neg_mu)
    (matL_braid_of_wordMatrix (M' := A'.map (Int.castRingHom ℂ))
      (by rw [wordMatrix_map, wordMatrix_map, hbraid]))
    (map_mul_kronecker hcomm) htr htr'

/-- The matrix of the `R` of `operatorOfInt` is the integer matrix `A`. -/
theorem toMatrix_operatorOfInt_R (A A' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) (a b : ℂˣ)
    (hA : A * A' = 1)
    (hbraid : wordMatrix A A' 3 [(0, true), (1, true), (0, true)] =
      wordMatrix A A' 3 [(1, true), (0, true), (1, true)])
    (hcomm : A * (shiftTwo ⊗ₖ shiftTwo) = (shiftTwo ⊗ₖ shiftTwo) * A)
    (htr : ∀ i k, ∑ x, ∑ y, A.map (Int.castRingHom ℂ) (i, x) (k, y) * mu 2 y x =
      if i = k then (a : ℂ) * (b : ℂ) else 0)
    (htr' : ∀ i k, ∑ x, ∑ y, A'.map (Int.castRingHom ℂ) (i, x) (k, y) * mu 2 y x =
      if i = k then (a : ℂ)⁻¹ * (b : ℂ) else 0) :
    LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)
      (operatorOfInt e A A' a b hA hbraid hcomm htr htr').R.toLinearMap =
        A.map (Int.castRingHom ℂ) := by
  unfold operatorOfInt
  exact EnhancedYangBaxterOperator.toMatrix_ofMatrix_R ..

/-- The matrix of the `μ` of `operatorOfInt` is `μ_K`. -/
theorem toMatrix_operatorOfInt_μ (A A' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) (a b : ℂˣ)
    (hA : A * A' = 1)
    (hbraid : wordMatrix A A' 3 [(0, true), (1, true), (0, true)] =
      wordMatrix A A' 3 [(1, true), (0, true), (1, true)])
    (hcomm : A * (shiftTwo ⊗ₖ shiftTwo) = (shiftTwo ⊗ₖ shiftTwo) * A)
    (htr : ∀ i k, ∑ x, ∑ y, A.map (Int.castRingHom ℂ) (i, x) (k, y) * mu 2 y x =
      if i = k then (a : ℂ) * (b : ℂ) else 0)
    (htr' : ∀ i k, ∑ x, ∑ y, A'.map (Int.castRingHom ℂ) (i, x) (k, y) * mu 2 y x =
      if i = k then (a : ℂ)⁻¹ * (b : ℂ) else 0) :
    LinearMap.toMatrix e e (operatorOfInt e A A' a b hA hbraid hcomm htr htr').μ.toLinearMap =
      mu 2 := by
  unfold operatorOfInt
  exact EnhancedYangBaxterOperator.toMatrix_ofMatrix_μ ..

/-- The enhanced Yang–Baxter operator on a space with basis `e₀`, `e₁` whose `R` has Kashaev's
R-matrix for `N = 2`, whose `μ` has the matrix `μ_K`, and with given scalars `a`, `b` such that
`a b = -i` and `a⁻¹ b = i`. -/
noncomputable def operator (a b : ℂˣ) (hab : (a : ℂ) * (b : ℂ) = -I)
    (hab' : (a : ℂ)⁻¹ * (b : ℂ) = I) : EnhancedYangBaxterOperator V :=
  operatorOfInt e rTwo rTwoInv a b rTwo_mul_rTwoInv wordMatrix_rTwo_braid rTwo_mul_kronecker
    (fun i k => by rw [← rMatrix_eq_map, sum_rMatrix_mul_mu, hab])
    (fun i k => by rw [sum_rTwoInv_mul_mu, hab'])

/-- The matrix of the `R` of `operator` is Kashaev's R-matrix. -/
theorem toMatrix_operator_R (a b : ℂˣ) (hab : (a : ℂ) * (b : ℂ) = -I)
    (hab' : (a : ℂ)⁻¹ * (b : ℂ) = I) :
    LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)
      (operator e a b hab hab').R.toLinearMap = rMatrix 2 := by
  rw [rMatrix_eq_map]
  exact toMatrix_operatorOfInt_R ..

/-- The matrix of the `μ` of `operator` is `μ_K`. -/
theorem toMatrix_operator_μ (a b : ℂˣ) (hab : (a : ℂ) * (b : ℂ) = -I)
    (hab' : (a : ℂ)⁻¹ * (b : ℂ) = I) :
    LinearMap.toMatrix e e (operator e a b hab hab').μ.toLinearMap = mu 2 :=
  toMatrix_operatorOfInt_μ ..

/-- The first scalar of `operator`. -/
theorem operator_a (a b : ℂˣ) (hab : (a : ℂ) * (b : ℂ) = -I) (hab' : (a : ℂ)⁻¹ * (b : ℂ) = I) :
    (operator e a b hab hab').a = a :=
  rfl

/-- The second scalar of `operator`. -/
theorem operator_b (a b : ℂˣ) (hab : (a : ℂ) * (b : ℂ) = -I) (hab' : (a : ℂ)⁻¹ * (b : ℂ) = I) :
    (operator e a b hab hab').b = b :=
  rfl

/-- The enhanced Yang–Baxter operator on a space with basis `e₀`, `e₁` whose `R` has the
transpose of Kashaev's R-matrix for `N = 2`, whose `μ` has the matrix `μ_K`, and with the
scalars `-i` and `1`: the transpose of `R_K` also satisfies the axioms with `μ_K`, because
`μ_K` is symmetric for `N = 2`. -/
noncomputable def operatorTranspose : EnhancedYangBaxterOperator V :=
  operatorOfInt e rTwo.transpose rTwoInv.transpose (Units.mk0 (-I) (neg_ne_zero.mpr I_ne_zero))
    1 (by decide) (by decide) (by decide)
    (fun i k => by
      fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two, KinkTwo.mu_apply, rTwo])
    (fun i k => by
      fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two, KinkTwo.mu_apply, rTwoInv])

/-- The matrix of the `R` of `operatorTranspose` is the transpose of Kashaev's R-matrix. -/
theorem toMatrix_operatorTranspose_R :
    LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)
      (operatorTranspose e).R.toLinearMap = (rMatrix 2).transpose := by
  rw [rMatrix_eq_map, ← Matrix.transpose_map]
  exact toMatrix_operatorOfInt_R ..

/-- The matrix of the `μ` of `operatorTranspose` is `μ_K`. -/
theorem toMatrix_operatorTranspose_μ :
    LinearMap.toMatrix e e (operatorTranspose e).μ.toLinearMap = mu 2 :=
  toMatrix_operatorOfInt_μ ..

/-- The first scalar of `operatorTranspose` is `-i`. -/
theorem operatorTranspose_a : ((operatorTranspose e).a : ℂ) = -I :=
  rfl

/-- The second scalar of `operatorTranspose` is `1`. -/
theorem operatorTranspose_b : ((operatorTranspose e).b : ℂ) = 1 :=
  rfl

/-- The scalars of an enhanced Yang–Baxter operator whose `R` has Kashaev's R-matrix for
`N = 2` and whose `μ` has the matrix `μ_K` satisfy `a b = -i`. -/
theorem a_mul_b (S : EnhancedYangBaxterOperator V)
    (hR : LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap =
      rMatrix 2)
    (hμ : LinearMap.toMatrix e e S.μ.toLinearMap = mu 2) : (S.a : ℂ) * (S.b : ℂ) = -I := by
  have h := S.sum_toMatrix_R_mul_toMatrix_μ e 0 0
  rw [hR, hμ, sum_rMatrix_mul_mu, if_pos rfl, if_pos rfl] at h
  exact h.symm

/-- The scalars of an enhanced Yang–Baxter operator whose `R` has Kashaev's R-matrix for
`N = 2` and whose `μ` has the matrix `μ_K` satisfy `a⁻¹ b = i`. -/
theorem a_inv_mul_b (S : EnhancedYangBaxterOperator V)
    (hR : LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap =
      rMatrix 2)
    (hμ : LinearMap.toMatrix e e S.μ.toLinearMap = mu 2) : (S.a : ℂ)⁻¹ * (S.b : ℂ) = I := by
  have h := S.sum_toMatrix_R_symm_mul_toMatrix_μ e 0 0
  rw [S.toMatrix_R_symm e, hR, rMatrix_inv, hμ, sum_rTwoInv_mul_mu, if_pos rfl, if_pos rfl] at h
  exact h.symm

end Operator

end EnhancedTwo

end Kashaev
