/-
The sign of the determinant of a symmetric matrix by its inertia.
-/
import Canon.Lemmas.Inertia.Basic

/-!
# The sign of a determinant and the negative inertia

The determinant of a real symmetric matrix is the product of its eigenvalues, so it is its
absolute value times `-1` to the number of negative eigenvalues.

## Main results

* `Matrix.det_eq_neg_one_pow_negInertia_mul_abs`
* `Matrix.det_eq_neg_one_pow_negInertia_mul_natAbs`
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a real symmetric matrix has the sign given by the number of negative
eigenvalues. -/
theorem det_eq_neg_one_pow_negInertia_mul_abs {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B.det = (-1) ^ B.negInertia * |B.det| := by
  rw [hB.det_eq_prod_eigenvalues, negInertia_eq_card_of_isHermitian hB, Fintype.card_subtype,
    Finset.abs_prod]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [abs_of_neg h, neg_one_mul, neg_neg]
  · rw [abs_of_nonneg (not_lt.1 h), one_mul]

/-- The determinant of a symmetric integer matrix has the sign given by the number of negative
eigenvalues of the matrix read over the reals. -/
theorem det_eq_neg_one_pow_negInertia_mul_natAbs {A : Matrix n n ℤ} (hA : A.IsSymm) :
    A.det = (-1) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia * (A.det.natAbs : ℤ) := by
  have hB : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hA.eq]
  have h := det_eq_neg_one_pow_negInertia_mul_abs hB
  rw [show (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) from ((Int.castRingHom ℝ).map_det A).symm,
    ← Int.cast_abs] at h
  rw [← Int.abs_eq_natAbs]
  exact_mod_cast h

end Matrix
