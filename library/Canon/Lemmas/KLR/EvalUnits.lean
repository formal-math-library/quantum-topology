/-
Values of polynomials in two variables at multiples of the arguments.
-/
import Canon.Lemmas.KLR.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Values of polynomials at multiples of the arguments

The quiver Hecke relations use the values of a polynomial `p` in two variables and of its divided
difference. When `p(a u, b v) = c q(u, v)` for units `a`, `b`, `c`, the values of `p` at the
multiples `a x` and `b y` are the multiples by `c` of the values of `q` at `x` and `y`.

## Main results

* `KLRAlgebra.evalTwo_smul_smul`: the values of the polynomials.
* `KLRAlgebra.divDiff_smul_smul`: the values of the divided differences.
-/

universe u

open MvPolynomial

namespace KLRAlgebra

variable {k : Type u} [CommRing k]

/-- The coefficients of `p(a u, b v)`. -/
theorem coeff_aeval_C_mul_X (a b : k) (p : MvPolynomial (Fin 2) k) (m : Fin 2 →₀ ℕ) :
    coeff m (aeval ![C a * X 0, C b * X 1] p) = a ^ m 0 * b ^ m 1 * coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial n r =>
    have h : aeval ![C a * X 0, C b * X 1] (monomial n r) =
        monomial n (a ^ n 0 * b ^ n 1 * r) := by
      rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, map_mul,
        map_pow]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hn
    · rw [hn]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

variable {a b c : kˣ} {p q : MvPolynomial (Fin 2) k}

/-- The coefficients of `p` and `q` when `p(a u, b v) = c q(u, v)`. -/
theorem mul_coeff_eq_of_aeval_eq
    (h : aeval ![C (a : k) * X 0, C (b : k) * X 1] p = C (c : k) * q) (m : Fin 2 →₀ ℕ) :
    (a : k) ^ m 0 * (b : k) ^ m 1 * coeff m p = c * coeff m q := by
  rw [← coeff_aeval_C_mul_X, h, coeff_C_mul]

/-- The polynomials `p` and `q` have the same monomials when `p(a u, b v) = c q(u, v)`. -/
theorem support_eq_of_aeval_eq
    (h : aeval ![C (a : k) * X 0, C (b : k) * X 1] p = C (c : k) * q) : p.support = q.support := by
  ext m
  have h1 := mul_coeff_eq_of_aeval_eq h m
  rw [mem_support_iff, mem_support_iff, not_iff_not]
  constructor
  · intro h2
    rw [h2, mul_zero] at h1
    exact (Units.mul_right_eq_zero c).1 h1.symm
  · intro h2
    rw [h2, mul_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul] at h1
    exact (Units.mul_right_eq_zero _).1 h1

variable {A : Type*} [Semiring A] [Algebra k A]

/-- The value of `p` at multiples of the arguments, when `p(a u, b v) = c q(u, v)`. -/
theorem evalTwo_smul_smul (h : aeval ![C (a : k) * X 0, C (b : k) * X 1] p = C (c : k) * q)
    (e x y : A) : evalTwo p e ((a : k) • x) ((b : k) • y) = (c : k) • evalTwo q e x y := by
  rw [evalTwo, evalTwo, support_eq_of_aeval_eq h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul, ← mul_coeff_eq_of_aeval_eq h]
  simp only [smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  ring

/-- The value of the divided difference of `p` at multiples of the arguments, when
`p(a u, b v) = c q(u, v)`. -/
theorem divDiff_smul_smul (h : aeval ![C (a : k) * X 0, C (b : k) * X 1] p = C (c : k) * q)
    (e x y z : A) : (a : k) • divDiff p e ((a : k) • x) ((b : k) • y) ((a : k) • z) =
      (c : k) • divDiff q e x y z := by
  rw [divDiff, divDiff, support_eq_of_aeval_eq h, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul, smul_smul, ← mul_coeff_eq_of_aeval_eq h, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨i, hi⟩ : ∃ i, m 0 = j + i + 1 := ⟨m 0 - 1 - j, by have := Finset.mem_range.1 hj; omega⟩
  rw [show m 0 - 1 - j = i by omega, hi]
  simp only [smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  ring

end KLRAlgebra
