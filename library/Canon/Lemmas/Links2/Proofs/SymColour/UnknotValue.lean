import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.SymmetricColoured.Unknot

/-!
# The unknot coloured by symmetric powers

The proofs take the invariant of the unknot coloured by a symmetric power at arbitrary non-zero
elements `a` and `q` of a field. The official invariant is a rational function in two variables.
This file proves that the first is the value of the second at `a` and `q`, wherever the denominator
of the invariant does not vanish; at the two variables themselves the two are equal.
-/

namespace Published2.Links.SymColour

open Finset Homfly Homfly.SymColour MvPolynomial QHolonomic

/-- The official invariant of the unknot is that of the proofs at the two variables. -/
theorem symmetricUnknotValue_eq_unknotValue (r : ℕ) :
    symmetricUnknotValue r = unknotValue AQField.a AQField.q r := by
  refine prod_congr rfl fun i _ => ?_
  rw [brc, zpow_neg, ← Nat.cast_succ, zpow_natCast, shiftBrc_eq]
  simp [mul_comm]

section Value

variable {K : Type*} [Field K]

/-- The value at `a` and `q` of a polynomial in two variables with integer coefficients. -/
noncomputable def valueAt (a q : Kˣ) : MvPolynomial (Fin 2) ℤ →+* K :=
  eval₂Hom (Int.castRingHom K) ![(a : K), (q : K)]

/-- The denominator of the invariant of the unknot. -/
noncomputable def denominator (r : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∏ i ∈ range r, X 0 * (X 1 ^ (2 * (i + 1)) - 1)

/-- The numerator of the invariant of the unknot. -/
noncomputable def numerator (r : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∏ i ∈ range r, X 1 * (X 0 ^ 2 * X 1 ^ (2 * i) - 1)

/-- The value of the denominator. -/
theorem valueAt_denominator (a q : Kˣ) (r : ℕ) :
    valueAt a q (denominator r) = ∏ i ∈ range r, (a : K) * ((q : K) ^ (2 * (i + 1)) - 1) := by
  simp [valueAt, denominator, map_prod]

/-- The denominator vanishes at no `a` and `q` for which the squares of `q`, …, `q ^ r` differ from
one. -/
theorem valueAt_denominator_ne_zero (a q : Kˣ) {r : ℕ}
    (hq : ∀ i, 0 < i → i ≤ r → q ^ (2 * i) ≠ 1) : valueAt a q (denominator r) ≠ 0 := by
  rw [valueAt_denominator]
  refine prod_ne_zero_iff.2 fun i hi => mul_ne_zero a.ne_zero fun h => ?_
  exact hq (i + 1) i.succ_pos (mem_range.1 hi) (Units.ext (by simpa using sub_eq_zero.1 h))

/-- The invariant of the proofs is the quotient of the numerator and the denominator. -/
theorem unknotValue_mul_valueAt_denominator (a q : Kˣ) {r : ℕ}
    (hq : ∀ i, 0 < i → i ≤ r → q ^ (2 * i) ≠ 1) :
    unknotValue a q r * valueAt a q (denominator r) = valueAt a q (numerator r) := by
  rw [valueAt_denominator, unknotValue, ← prod_mul_distrib, numerator, map_prod]
  refine prod_congr rfl fun i hi => ?_
  have h1 : (q : K) ^ (2 * (i + 1)) - 1 ≠ 0 := fun h =>
    hq (i + 1) i.succ_pos (mem_range.1 hi) (Units.ext (by simpa using sub_eq_zero.1 h))
  have h2 : brc q ((i : ℤ) + 1) = ((q : K) ^ (2 * (i + 1)) - 1) / (q : K) ^ (i + 1) := by
    have := q.ne_zero
    rw [brc, zpow_neg, ← Nat.cast_add_one, zpow_natCast]
    push_cast
    field_simp
    ring
  have h3 : shiftBrc a q i = ((a : K) ^ 2 * (q : K) ^ (2 * i) - 1) / (a * (q : K) ^ i) := by
    have := q.ne_zero
    have := a.ne_zero
    rw [shiftBrc_eq, zpow_neg, zpow_natCast]
    field_simp
    ring
  rw [h2, h3]
  simp only [valueAt, map_mul, map_sub, map_pow, map_one, coe_eval₂Hom, eval₂_X]
  have := q.ne_zero
  have := a.ne_zero
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

end Value

/-- Polynomials with integer coefficients are determined by their values at the two variables. -/
theorem valueAt_AQField_injective : Function.Injective (valueAt AQField.a AQField.q) := by
  have h : valueAt AQField.a AQField.q =
      (algebraMap (MvPolynomial (Fin 2) ℚ) AQField).comp (map (Int.castRingHom ℚ)) := by
    refine ringHom_ext (fun n => ?_) fun i => ?_
    · simp [valueAt]
    · fin_cases i <;> simp [valueAt, AQField.a, AQField.q, AQField.var]
  rw [h, RingHom.coe_comp]
  exact (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField).comp
    (map_injective _ Int.cast_injective)

/-- The invariant of the unknot in the proofs is the value of the official invariant. Let the
official invariant of the colour `r` be the quotient of the polynomials `n` and `d` with integer
coefficients. Then the invariant of the proofs at `a` and `q` is the quotient of the values of `n`
and `d` at `a` and `q`. This holds in every field, for all `a` and `q` such that none of the squares
of `q`, …, `q ^ r` is one, which is the condition that the invariant has a value there. -/
theorem unknotValue_mul_valueAt {K : Type*} [Field K] (a q : Kˣ) {r : ℕ}
    (hq : ∀ i, 0 < i → i ≤ r → q ^ (2 * i) ≠ 1) {n d : MvPolynomial (Fin 2) ℤ}
    (h : symmetricUnknotValue r * valueAt AQField.a AQField.q d =
      valueAt AQField.a AQField.q n) :
    unknotValue a q r * valueAt a q d = valueAt a q n := by
  have hgen : ∀ i, 0 < i → i ≤ r → AQField.q ^ (2 * i) ≠ 1 := fun i hi _ h0 => by
    have h1 : valueAt AQField.a AQField.q (X 1 ^ (2 * i)) = valueAt AQField.a AQField.q 1 := by
      simpa [valueAt] using congrArg Units.val h0
    have h2 := congrArg totalDegree (valueAt_AQField_injective h1)
    rw [totalDegree_X_pow, totalDegree_one] at h2
    omega
  have h1 : numerator r * d = n * denominator r := valueAt_AQField_injective (by
    rw [map_mul, map_mul, ← h, ← unknotValue_mul_valueAt_denominator _ _ hgen,
      symmetricUnknotValue_eq_unknotValue]
    ring)
  have h2 := congrArg (valueAt a q) h1
  rw [map_mul, map_mul, ← unknotValue_mul_valueAt_denominator a q hq] at h2
  refine mul_right_cancel₀ (valueAt_denominator_ne_zero a q hq) ?_
  linear_combination h2

end Published2.Links.SymColour
