/-
Exchanging the two variables of a Laurent polynomial in two variables.
-/
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Exchanging the variables of `R[T;T⁻¹][T;T⁻¹]`

For Laurent polynomials in an outer and an inner variable the exchange of the two variables is a
ring homomorphism, and the coefficient of `(j, k)` of a polynomial is the coefficient of `(k, j)`
of its image.  So the exponents of the inner variable are read off as the support of the image.
-/

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The powers of the variable as a unit. -/
theorem unit_T_zpow {S : Type*} [CommRing S] (n : ℤ) :
    (((isUnit_T 1).unit ^ n : (S[T;T⁻¹])ˣ) : S[T;T⁻¹]) = T n := by
  induction n with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    refine (Units.eq_mul_inv_iff_mul_eq _).2 ?_ |>.symm
    rw [IsUnit.unit_spec, ← T_add]
    congr 1
    ring

/-- The coefficients of a monomial. -/
theorem coeff_C_mul_T {S : Type*} [Semiring S] (a : S) (n m : ℤ) :
    (C a * T n).coeff m = if n = m then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The outer variable of `R[T;T⁻¹][T;T⁻¹]` as an inner unit. -/
noncomputable def innerUnit : (R[T;T⁻¹][T;T⁻¹])ˣ :=
  Units.map (C : R[T;T⁻¹] →+* R[T;T⁻¹][T;T⁻¹]).toMonoidHom (isUnit_T 1).unit

/-- The value of a power of `innerUnit`. -/
theorem innerUnit_zpow (n : ℤ) :
    ((innerUnit ^ n : (R[T;T⁻¹][T;T⁻¹])ˣ) : R[T;T⁻¹][T;T⁻¹]) = C (T n) := by
  rw [innerUnit, ← map_zpow]
  exact congrArg C (unit_T_zpow n)

/-- The ring homomorphism that exchanges the two variables. -/
noncomputable def swapVar : R[T;T⁻¹][T;T⁻¹] →+* R[T;T⁻¹][T;T⁻¹] :=
  eval₂ (eval₂ ((C : R[T;T⁻¹] →+* R[T;T⁻¹][T;T⁻¹]).comp C) (isUnit_T 1).unit) innerUnit

/-- The image of a monomial. -/
theorem swapVar_monomial (r : R) (j k : ℤ) :
    swapVar (C (C r * T k) * T j) = C (C r * T j) * T k := by
  rw [swapVar, eval₂_C_mul_T, eval₂_C_mul_T, innerUnit_zpow, unit_T_zpow,
    RingHom.comp_apply, map_mul, mul_right_comm]

/-- The exchange sends the outer variable to the inner one. -/
theorem swapVar_T (j : ℤ) : swapVar (T j : R[T;T⁻¹][T;T⁻¹]) = C (T j) := by
  simpa using swapVar_monomial (1 : R) j 0

/-- **The coefficients of the exchanged polynomial.** -/
theorem coeff_coeff_swapVar (f : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((swapVar f).coeff k).coeff j = (f.coeff j).coeff k := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n g =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hp hq ⊢
      rw [hp, hq]
    | C_mul_T m r =>
      rw [swapVar_monomial, coeff_C_mul_T, coeff_C_mul_T]
      by_cases hm : m = k
      · by_cases hn : n = j
        · simp [hm, hn, coeff_C_mul_T]
        · simp [hm, hn, coeff_C_mul_T]
      · by_cases hn : n = j
        · simp [hm, hn, coeff_C_mul_T]
        · simp [hm, hn]

end LaurentPolynomial
