import Canon.Algebra.LaurentDerivative
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Algebra.Polynomial.Derivative

/-!
# First properties of the derivative of Laurent polynomials

## Main results

* `LaurentPolynomial.derivative_C_mul_T`, `derivative_TB`, `derivative_C`: values on monomials.
* `LaurentPolynomial.coeff_derivative`: the coefficients of a derivative.
* `LaurentPolynomial.derivative_mul`: the Leibniz rule.
* `LaurentPolynomial.derivative_C_mul`, `derivative_pow`, `derivative_prod`: constant factors,
  powers and finite products.
* `LaurentPolynomial.derivative_toLaurent`: agreement with `Polynomial.derivative`.
* `LaurentPolynomial.derivative_invert`: the chain rule for the substitution `T ↦ T⁻¹`.
* `LaurentPolynomial.derivative_eq_zero_iff`: in characteristic zero only constants have
  derivative zero.
* `LaurentPolynomial.eval₂_one_derivative_derivative`: the second derivative at `T = 1` is
  `∑ n (n - 1) aₙ`; over `ℤ` it is even, and for a Laurent polynomial invariant under
  `T ↦ T⁻¹` it equals `2 ∑_{n > 0} n² aₙ`, while the first derivative vanishes at `T = 1`.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

section Ring

variable {R : Type*} [Ring R]

/-- The derivative of the monomial with exponent `n` and coefficient `a`. -/
theorem derivative_singleB (n : ℤ) (a : R) :
    derivative (AddMonoidAlgebra.single n a : R[T;T⁻¹]) =
      AddMonoidAlgebra.single (n - 1) (n • a) := by
  simp only [derivative, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single,
    LinearMap.smul_apply, AddMonoidAlgebra.lsingle_apply]
  rw [← AddMonoidAlgebra.coeff_inj]
  ext m
  simp [mul_assoc]

/-- The derivative of `a T ^ n` is `(n a) T ^ (n - 1)`. -/
theorem derivative_C_mul_T (a : R) (n : ℤ) :
    derivative (C a * T n : R[T;T⁻¹]) = C (n • a) * T (n - 1) := by
  rw [← single_eq_C_mul_T, derivative_singleB, single_eq_C_mul_T]

/-- The derivative of `T ^ n` is `n T ^ (n - 1)`, for every integer `n`. -/
theorem derivative_TB (n : ℤ) : derivative (T n : R[T;T⁻¹]) = n • T (n - 1) := by
  have h := derivative_C_mul_T (1 : R) n
  simp only [map_one, one_mul] at h
  rw [h]
  simp

/-- The derivative of a constant is zero. -/
theorem derivative_C (a : R) : derivative (C a : R[T;T⁻¹]) = 0 := by
  simpa using derivative_C_mul_T a 0

/-- The derivative of `1` is zero. -/
theorem derivative_one : derivative (1 : R[T;T⁻¹]) = 0 := by
  simpa using derivative_C (1 : R)

/-- The coefficient of `T ^ n` in the derivative of `f` is `(n + 1)` times the coefficient of
`T ^ (n + 1)` in `f`. -/
theorem coeff_derivative (f : R[T;T⁻¹]) (n : ℤ) :
    (derivative f).coeff n = (n + 1) • f.coeff (n + 1) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T m a =>
    rw [derivative_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : m = n + 1
    · subst h; simp
    · have h' : ¬ (m - 1 = n) := fun h' => h (by omega)
      simp [h, h']

/-- The Leibniz rule for the derivative of Laurent polynomials. -/
theorem derivative_mul (f g : R[T;T⁻¹]) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; abel
  | C_mul_T m a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; abel
    | C_mul_T n b =>
      simp only [← single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single, derivative_singleB]
      have h1 : m - 1 + n = m + n - 1 := by ring
      have h2 : m + (n - 1) = m + n - 1 := by ring
      rw [h1, h2, ← AddMonoidAlgebra.single_add]
      congr 1
      rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_add, add_mul, mul_assoc,
        ← mul_assoc a, ← (Int.cast_commute n a).eq, mul_assoc]

/-- On polynomials the derivative of Laurent polynomials is `Polynomial.derivative`. -/
theorem derivative_toLaurent (p : Polynomial R) :
    derivative (Polynomial.toLaurent p) = Polynomial.toLaurent (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, derivative_C_mul_T, Polynomial.derivative_monomial,
      Polynomial.toLaurent_C_mul_T]
    rcases n with _ | n
    · simp
    · have h : ((n + 1 : ℕ) : ℤ) • a = a * ((n + 1 : ℕ) : R) := by
        rw [zsmul_eq_mul, Int.cast_natCast, (Nat.cast_commute (n + 1) a).eq]
      rw [h]
      simp

/-- Over a ring of characteristic zero without zero divisors, a Laurent polynomial has
derivative zero exactly when it is constant. -/
theorem derivative_eq_zero_iff [NoZeroDivisors R] [CharZero R] {f : R[T;T⁻¹]} :
    derivative f = 0 ↔ ∃ a : R, f = C a := by
  constructor
  · intro h
    refine ⟨f.coeff 0, ?_⟩
    ext n
    rw [← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hn
    · rw [hn]
    · have h1 := coeff_derivative f (n - 1)
      rw [h, sub_add_cancel, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zsmul_eq_mul] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd (Int.cast_eq_zero.mp h2) (fun h3 => hn h3.symm)
      · exact h2
  · rintro ⟨a, rfl⟩
    exact derivative_C a

/-- A constant factor on the left comes out of the derivative: `D(c g) = c D(g)`. -/
theorem derivative_C_mul (c : R) (g : R[T;T⁻¹]) : derivative (C c * g) = C c * derivative g := by
  rw [derivative_mul, derivative_C, zero_mul, zero_add]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- The chain rule for the substitution `T ↦ T⁻¹`: the derivative of `f (T⁻¹)` is
`-T⁻² f' (T⁻¹)`. -/
theorem derivative_invert (f : R[T;T⁻¹]) :
    derivative (invert f) = -(T (-2) * invert (derivative f)) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, neg_add]
  | C_mul_T n a =>
    simp only [map_mul, invert_C, invert_T, derivative_C_mul_T]
    have h : -n - 1 = -2 + -(n - 1) := by ring
    rw [h, T_add, neg_smul, map_neg, neg_mul, mul_left_comm]

/-- The value at `T = 1` of the derivative of `∑ aₙ T ^ n` is `∑ n aₙ`. -/
theorem eval₂_one_derivative (f : R[T;T⁻¹]) :
    eval₂ (RingHom.id R) 1 (derivative f) = f.coeff.sum fun n a => n • a := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp
  | C_mul_T n a =>
    rw [derivative_C_mul_T, ← single_eq_C_mul_T a n, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    simp

/-- The value at `T = 1` of the second derivative of `∑ aₙ T ^ n` is `∑ n (n - 1) aₙ`. -/
theorem eval₂_one_derivative_derivative (f : R[T;T⁻¹]) :
    eval₂ (RingHom.id R) 1 (derivative (derivative f)) =
      f.coeff.sum fun n a => (n * (n - 1)) • a := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      <;> simp
  | C_mul_T n a =>
    rw [derivative_C_mul_T, derivative_C_mul_T, ← single_eq_C_mul_T a n,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp only [eval₂_C_mul_T, RingHom.id_apply, one_zpow, Units.val_one, mul_one, mul_smul]
    exact smul_comm _ _ _

/-- The derivative of a power: `D(f ^ n) = n f ^ (n - 1) D(f)`. -/
theorem derivative_pow (f : R[T;T⁻¹]) (n : ℕ) :
    derivative (f ^ n) = (n : R[T;T⁻¹]) * f ^ (n - 1) * derivative f := by
  induction n with
  | zero => simp [derivative_one]
  | succ n ih =>
    rw [pow_succ, derivative_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- The derivative of a finite product: `D(∏ gᵢ) = ∑ D(gᵢ) ∏_{j ≠ i} gⱼ`. -/
theorem derivative_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → R[T;T⁻¹]) :
    derivative (∏ i ∈ s, g i) = ∑ i ∈ s, derivative (g i) * ∏ j ∈ s.erase i, g j := by
  induction s using Finset.induction_on with
  | empty => simp [derivative_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

end CommRing

section Int

/-- The second derivative of an integral Laurent polynomial takes an even value at `T = 1`,
so that half of it is an integer. -/
theorem even_eval₂_one_derivative_derivative (f : ℤ[T;T⁻¹]) :
    Even (eval₂ (RingHom.id ℤ) 1 (derivative (derivative f))) := by
  rw [eval₂_one_derivative_derivative, Finsupp.sum]
  refine Finset.even_sum _ fun n _ => ?_
  rw [smul_eq_mul]
  exact (Int.even_mul_pred_self n).mul_right _

/-- The second derivatives at `T = 1` of `f (T)` and of `f (T⁻¹)` add up to twice the sum of
`n² aₙ` over all exponents `n ≠ 0`, written as the two sums over the positive exponents of `f (T)`
and of `f (T⁻¹)`. -/
theorem eval₂_one_derivative_derivative_add_invert (f : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative f)) +
        eval₂ (RingHom.id ℤ) 1 (derivative (derivative (invert f))) =
      2 * ((f.coeff.sum fun n a => if 0 < n then n ^ 2 * a else 0) +
        (invert f).coeff.sum fun n a => if 0 < n then n ^ 2 * a else 0) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hsum : ∀ u v : ℤ[T;T⁻¹],
        ((u + v).coeff.sum fun n a => if 0 < n then n ^ 2 * a else 0) =
          (u.coeff.sum fun n a => if 0 < n then n ^ 2 * a else 0) +
            (v.coeff.sum fun n a => if 0 < n then n ^ 2 * a else 0) := by
      intro u v
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro n; simp
      · intro n a b; split_ifs <;> ring
    simp only [map_add, hsum]
    linarith
  | C_mul_T m a =>
    have hinv : invert (C a * T m : ℤ[T;T⁻¹]) = C a * T (-m) := by simp
    have hc : ∀ k : ℤ, (C a * T k : ℤ[T;T⁻¹]).coeff = Finsupp.single k a := by
      intro k; rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    rw [hinv, hc, hc, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [derivative_C_mul_T, eval₂_C_mul_T, RingHom.id_apply, one_zpow, Units.val_one,
      mul_one, smul_eq_mul]
    rcases lt_trichotomy m 0 with h | h | h
    · have h1 : ¬ (0 < m) := by omega
      have h2 : 0 < -m := by omega
      simp only [h1, h2, if_true, if_false]; ring
    · subst h; simp
    · have h1 : 0 < m := h
      have h2 : ¬ (0 < -m) := by omega
      simp only [h1, h2, if_true, if_false]; ring

/-- For an integral Laurent polynomial `a₀ + ∑_{n > 0} aₙ (T ^ n + T ^ (-n))` that is invariant
under `T ↦ T⁻¹`, the second derivative at `T = 1` is `2 ∑_{n > 0} n² aₙ`. -/
theorem eval₂_one_derivative_derivative_of_invert_eq {f : ℤ[T;T⁻¹]} (hf : invert f = f) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative f)) =
      2 * f.coeff.sum fun n a => if 0 < n then n ^ 2 * a else 0 := by
  have h := eval₂_one_derivative_derivative_add_invert f
  rw [hf] at h
  linarith

/-- The first derivative of an integral Laurent polynomial that is invariant under `T ↦ T⁻¹`
vanishes at `T = 1`. -/
theorem eval₂_one_derivative_of_invert_eq {f : ℤ[T;T⁻¹]} (hf : invert f = f) :
    eval₂ (RingHom.id ℤ) 1 (derivative f) = 0 := by
  have h := congrArg (eval₂ (RingHom.id ℤ) 1) (derivative_invert f)
  rw [hf, map_neg, map_mul, eval₂_invert, inv_one, eval₂_T, one_zpow, Units.val_one, one_mul] at h
  omega

end Int

end LaurentPolynomial
