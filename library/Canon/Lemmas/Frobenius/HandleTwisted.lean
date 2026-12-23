/-
The product of the two legs of the coproduct of the identity, in either order, for a twisted
trace on a matrix algebra.
-/
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Frobenius.TensorSquare

/-!
# The element `μ (Δ 1)` for a twisted trace on matrices

The matrix algebra with the twisted trace `a ↦ tr (a * u)` of an invertible matrix `u` is a
Frobenius algebra which is not symmetric in general, and there the order of the two legs of
`Δ 1` matters:

* `Frobenius.mul'_comul_one_twistedMatrix`: the product of the first leg with the second is the
  trace of `u⁻¹` times the identity;
* `Frobenius.mul'_comm_comul_one_twistedMatrix`: the product of the second leg with the first
  is the size of the matrices times `u⁻¹`;
* `Frobenius.mul'_comm_comul_one_twistedMatrix_shear`: for `u = !![1, 1; 0, 1]` the latter is
  `!![2, -2; 0, 2]`.
-/

open scoped TensorProduct

namespace Frobenius

section Twisted

variable (R : Type*) [CommSemiring R]

/-- For the matrix algebra with the twisted trace `a ↦ tr (a * u)` as counit, `μ (Δ 1)` is the
trace of `u⁻¹` times the identity. -/
theorem mul'_comul_one_twistedMatrix (n : Type*) [Fintype n] [DecidableEq n]
    (u : (Matrix n n R)ˣ) :
    LinearMap.mul' R (Matrix n n R) ((twistedMatrixCoalgebra R n u).comul 1) =
      Matrix.trace (↑u⁻¹ : Matrix n n R) • (1 : Matrix n n R) := by
  change LinearMap.mul' R (Matrix n n R) (copairingComul R _ _ _ 1) = _
  rw [mul'_copairingComul_one, Fintype.sum_prod_type]
  simp only [Matrix.single_mul_mul_single, one_mul, mul_one]
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.trace, Matrix.diag_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij, mul_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    exact if_neg fun h => hij (h.1.symm.trans h.2)

/-- For the matrix algebra with the twisted trace `a ↦ tr (a * u)` as counit, the product of the
two legs of `Δ 1` in the other order is the size of the matrices times `u⁻¹`. -/
theorem mul'_comm_comul_one_twistedMatrix (n : Type*) [Fintype n] [DecidableEq n]
    (u : (Matrix n n R)ˣ) :
    LinearMap.mul' R (Matrix n n R)
        (TensorProduct.comm R _ _ ((twistedMatrixCoalgebra R n u).comul 1)) =
      Fintype.card n • (↑u⁻¹ : Matrix n n R) := by
  change LinearMap.mul' R (Matrix n n R) (TensorProduct.comm R _ _ (copairingComul R _ _ _ 1)) = _
  rw [copairingComul_apply, map_sum, map_sum, Fintype.sum_prod_type]
  simp only [one_mul, TensorProduct.comm_tmul, LinearMap.mul'_apply, ← mul_assoc,
    Matrix.single_mul_single_same, mul_one]
  rw [← Finset.sum_mul, Matrix.sum_single_one, one_mul, Finset.sum_const, Finset.card_univ]

/-- For the twisted trace of the matrix `!![1, 1; 0, 1]` on the `2 × 2` integer matrices, the
product of the two legs of `Δ 1` in the other order is `!![2, -2; 0, 2]`. -/
theorem mul'_comm_comul_one_twistedMatrix_shear :
    LinearMap.mul' ℤ (Matrix (Fin 2) (Fin 2) ℤ) (TensorProduct.comm ℤ _ _
      ((twistedMatrixCoalgebra ℤ (Fin 2) (MatrixWitness.shear ℤ)).comul 1)) =
        !![2, -2; 0, 2] := by
  rw [mul'_comm_comul_one_twistedMatrix, Fintype.card_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Twisted

end Frobenius
