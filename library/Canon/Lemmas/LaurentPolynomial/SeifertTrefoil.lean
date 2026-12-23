/-
The determinant `det (s S - s⁻¹ Sᵀ)` of the Seifert matrix of the trefoil knots.
-/
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The determinant `det (s S - s⁻¹ Sᵀ)` for the matrix with rows `-1, 1` and `0, -1`

The matrix `S` with rows `-1, 1` and `0, -1` is the usual Seifert matrix of a trefoil knot.  Its
determinant `det (s S - s⁻¹ Sᵀ)` is `s² - 1 + s⁻²`, the Alexander polynomial `t - 1 + t⁻¹` of the
trefoil knots in the variable `t = s ^ 2`, and this Laurent polynomial is not `1`.

* `Matrix.det_seifert_trefoil`: the value of the determinant;
* `LaurentPolynomial.T_two_sub_one_add_T_neg_two_ne_one`: it is not `1`;
* `LaurentPolynomial.mapDomain_two_mul_T_sub_one_add_T_neg`: it is `t - 1 + t⁻¹` with all
  exponents doubled.
-/

open LaurentPolynomial Matrix

/-- For `S = !![-1, 1; 0, -1]`, `det (s S - s⁻¹ Sᵀ) = s² - 1 + s⁻²`: the Alexander polynomial
`t - 1 + t⁻¹` of the trefoil knots in the variable `t = s ^ 2`. -/
theorem Matrix.det_seifert_trefoil :
    ((T 1 : ℤ[T;T⁻¹]) • (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).map C -
        (T (-1) : ℤ[T;T⁻¹]) • (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ.map C).det =
      T 2 - 1 + T (-2) := by
  have h1 : (T 1 * T 1 : ℤ[T;T⁻¹]) = T 2 := by rw [← T_add]; rfl
  have h2 : (T (-1) * T (-1) : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; rfl
  have h3 : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; exact T_zero
  simp only [det_fin_two, sub_apply, smul_apply, map_apply, transpose_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, map_neg, map_one,
    map_zero]
  linear_combination h1 + h2 - h3

/-- The Laurent polynomial `s² - 1 + s⁻²` is not `1`. -/
theorem LaurentPolynomial.T_two_sub_one_add_T_neg_two_ne_one :
    (T 2 - 1 + T (-2) : ℤ[T;T⁻¹]) ≠ 1 := by
  intro h
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h
  have h1 : ((1 : ℤ[T;T⁻¹]).coeff : ℤ →₀ ℤ) 2 = 0 := by
    have h3 := C_apply (1 : ℤ) 2
    rw [map_one] at h3
    simpa using h3
  simp [h1] at h2

/-- Doubling the exponents of `T - 1 + T⁻¹` gives `T² - 1 + T⁻²`. -/
theorem LaurentPolynomial.mapDomain_two_mul_T_sub_one_add_T_neg :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) =
      T 2 - 1 + T (-2) := by
  rw [← mapDomainRingHom_mulLeft_two_apply, map_add, map_sub, map_one,
    mapDomainRingHom_mulLeft_two_apply, mapDomainRingHom_mulLeft_two_apply,
    mapDomain_two_mul_T, mapDomain_two_mul_T]
  norm_num
