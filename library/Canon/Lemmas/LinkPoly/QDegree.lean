/-
Lemmas on the highest and lowest powers of `q` of rational functions of the bracket variable.
-/
import Canon.LinkPoly.QDegree
import Canon.Lemmas.StateSum.Extreme
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemmas on `LinkPoly.maxQDegree` and `LinkPoly.minQDegree`

* Both are additive on products and quotients of non-zero rational functions
  (`LinkPoly.maxQDegree_mul`, `LinkPoly.maxQDegree_div`, and the same for `minQDegree`).
* `LinkPoly.qDegree_toRatFunc`: for a Laurent polynomial in `A` with least exponent `a` and
  greatest exponent `b`, the highest power of `q` is `-a / 4` and the lowest is `-b / 4`.
-/

open scoped LaurentPolynomial
open Polynomial

namespace LinkPoly

variable {K : Type*} [Field K]

/-- The zero function has highest power of `q` equal to `0`, by convention. -/
theorem maxQDegree_zero : maxQDegree (0 : RatFunc K) = 0 := by
  simp [maxQDegree]

/-- The zero function has lowest power of `q` equal to `0`, by convention. -/
theorem minQDegree_zero : minQDegree (0 : RatFunc K) = 0 := by
  simp [minQDegree]

/-- The constant `1` has highest power of `q` equal to `0`. -/
theorem maxQDegree_one : maxQDegree (1 : RatFunc K) = 0 := by
  simp [maxQDegree]

/-- The constant `1` has lowest power of `q` equal to `0`. -/
theorem minQDegree_one : minQDegree (1 : RatFunc K) = 0 := by
  simp [minQDegree]

/-- The lowest exponent of a product of non-zero rational functions, read off from numerators
and denominators in lowest terms, is the sum of the lowest exponents of the factors. -/
theorem natTrailingDegree_num_mul {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((x * y).num.natTrailingDegree : ℤ) - (x * y).denom.natTrailingDegree =
      (x.num.natTrailingDegree - x.denom.natTrailingDegree) +
        (y.num.natTrailingDegree - y.denom.natTrailingDegree) := by
  have h := congrArg Polynomial.natTrailingDegree (RatFunc.num_denom_mul x y)
  rw [Polynomial.natTrailingDegree_mul (RatFunc.num_ne_zero (mul_ne_zero hx hy))
      (mul_ne_zero x.denom_ne_zero y.denom_ne_zero),
    Polynomial.natTrailingDegree_mul x.denom_ne_zero y.denom_ne_zero,
    Polynomial.natTrailingDegree_mul (mul_ne_zero (RatFunc.num_ne_zero hx) (RatFunc.num_ne_zero hy))
      (x * y).denom_ne_zero,
    Polynomial.natTrailingDegree_mul (RatFunc.num_ne_zero hx) (RatFunc.num_ne_zero hy)] at h
  omega

/-- The highest power of `q` of a product of non-zero rational functions is the sum of the
highest powers of the factors. -/
theorem maxQDegree_mul {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0) :
    maxQDegree (x * y) = maxQDegree x + maxQDegree y := by
  have h := natTrailingDegree_num_mul hx hy
  have h' : (((x * y).num.natTrailingDegree : ℤ) : ℚ) - ((x * y).denom.natTrailingDegree : ℤ) =
      ((x.num.natTrailingDegree : ℤ) - (x.denom.natTrailingDegree : ℤ)) +
        ((y.num.natTrailingDegree : ℤ) - (y.denom.natTrailingDegree : ℤ)) := by
    exact_mod_cast h
  simp only [maxQDegree]
  push_cast at h'
  linear_combination (-1 / 4 : ℚ) * h'

/-- The lowest power of `q` of a product of non-zero rational functions is the sum of the lowest
powers of the factors. -/
theorem minQDegree_mul {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0) :
    minQDegree (x * y) = minQDegree x + minQDegree y := by
  simp only [minQDegree, RatFunc.intDegree_mul hx hy]
  push_cast
  ring

/-- Passing to the inverse changes the sign of the highest power of `q`. -/
theorem maxQDegree_inv (x : RatFunc K) : maxQDegree x⁻¹ = -maxQDegree x := by
  by_cases hx : x = 0
  · simp [hx, maxQDegree_zero]
  · have h := maxQDegree_mul (inv_ne_zero hx) hx
    rw [inv_mul_cancel₀ hx, maxQDegree_one] at h
    linarith

/-- Passing to the inverse changes the sign of the lowest power of `q`. -/
theorem minQDegree_inv (x : RatFunc K) : minQDegree x⁻¹ = -minQDegree x := by
  simp only [minQDegree, RatFunc.intDegree_inv]
  push_cast
  ring

/-- The highest power of `q` of a quotient of non-zero rational functions is the difference of
the highest powers. -/
theorem maxQDegree_div {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0) :
    maxQDegree (x / y) = maxQDegree x - maxQDegree y := by
  rw [div_eq_mul_inv, maxQDegree_mul hx (inv_ne_zero hy), maxQDegree_inv]
  ring

/-- The lowest power of `q` of a quotient of non-zero rational functions is the difference of
the lowest powers. -/
theorem minQDegree_div {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0) :
    minQDegree (x / y) = minQDegree x - minQDegree y := by
  rw [div_eq_mul_inv, minQDegree_mul hx (inv_ne_zero hy), minQDegree_inv]
  ring

/-- For a polynomial in `A`, the highest power of `q` is minus a quarter of its lowest
exponent. -/
theorem maxQDegree_algebraMap (p : K[X]) :
    maxQDegree (algebraMap K[X] (RatFunc K) p) = -(p.natTrailingDegree : ℚ) / 4 := by
  simp [maxQDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

/-- For a polynomial in `A`, the lowest power of `q` is minus a quarter of its degree. -/
theorem minQDegree_algebraMap (p : K[X]) :
    minQDegree (algebraMap K[X] (RatFunc K) p) = -(p.natDegree : ℚ) / 4 := by
  simp [minQDegree]

/-- The power `A ^ n` has highest power of `q` equal to `-n / 4`. -/
theorem maxQDegree_X_pow (n : ℕ) : maxQDegree ((RatFunc.X : RatFunc K) ^ n) = -(n : ℚ) / 4 := by
  have h : (RatFunc.X : RatFunc K) ^ n = algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [h, maxQDegree_algebraMap, Polynomial.natTrailingDegree_X_pow]

/-- The power `A ^ n` has lowest power of `q` equal to `-n / 4`. -/
theorem minQDegree_X_pow (n : ℕ) : minQDegree ((RatFunc.X : RatFunc K) ^ n) = -(n : ℚ) / 4 := by
  have h : (RatFunc.X : RatFunc K) ^ n = algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [h, minQDegree_algebraMap, Polynomial.natDegree_X_pow]

/-- The Laurent monomial `A ^ n` is sent to the `n`-th power of the variable. -/
theorem toRatFunc_T (n : ℤ) : toRatFunc (LaurentPolynomial.T n) = (RatFunc.X : RatFunc ℚ) ^ n := by
  simp [toRatFunc, LaurentPolynomial.eval₂_T]

/-- An integer constant is sent to the same constant. -/
theorem toRatFunc_C (a : ℤ) : toRatFunc (LaurentPolynomial.C a) = (a : RatFunc ℚ) := by
  simp [toRatFunc]

/-- On polynomials, `toRatFunc` is the inclusion of polynomials into rational functions after
reading the integer coefficients as rational numbers. -/
theorem toRatFunc_toLaurent (p : ℤ[X]) :
    toRatFunc (Polynomial.toLaurent p) =
      algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  rw [toRatFunc, LaurentPolynomial.eval₂_toLaurent]
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  simp [Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1

/-- The coefficients of a polynomial read as a Laurent polynomial are its coefficients. -/
theorem coeff_toLaurent_natCast (p : ℤ[X]) (m : ℕ) :
    (Polynomial.toLaurent p).coeff (m : ℤ) = p.coeff m := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.cast_injective _ m

/-- A polynomial read as a Laurent polynomial has no negative exponents. -/
theorem coeff_toLaurent_of_neg (p : ℤ[X]) {k : ℤ} (hk : k < 0) :
    (Polynomial.toLaurent p).coeff k = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  have : (m : ℤ) = k := hm
  omega

/-- A Laurent polynomial with least exponent `a` and greatest exponent `b`, read as a rational
function, has highest power of `q` equal to `-a / 4` and lowest power of `q` equal to `-b / 4`. -/
theorem qDegree_toRatFunc {f : ℤ[T;T⁻¹]} {a b : ℤ} (h : StateSum.Extremes f a b) :
    toRatFunc f ≠ 0 ∧ maxQDegree (toRatFunc f) = -(a : ℚ) / 4 ∧
      minQDegree (toRatFunc f) = -(b : ℚ) / 4 := by
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have hcoeff : ∀ m : ℕ, p.coeff m = f.coeff ((m : ℤ) - n) := by
    intro m
    rw [← coeff_toLaurent_natCast, hp, mul_comm, StateSum.coeff_T_mul]
  have hneg : ∀ k : ℤ, k < 0 → f.coeff (k - n) = 0 := by
    intro k hk
    have := coeff_toLaurent_of_neg p hk
    rwa [hp, mul_comm, StateSum.coeff_T_mul] at this
  have han : 0 ≤ a + n := by
    by_contra hlt
    have := hneg (a + n) (by omega)
    rw [add_sub_cancel_right] at this
    exact h.1 this
  have hab : a ≤ b := (h.2.2 a h.1).2
  have hpa : p.coeff (a + n).toNat ≠ 0 := by
    rw [hcoeff, Int.toNat_of_nonneg han, add_sub_cancel_right]
    exact h.1
  have hpb : p.coeff (b + n).toNat ≠ 0 := by
    rw [hcoeff, Int.toNat_of_nonneg (by omega), add_sub_cancel_right]
    exact h.2.1
  have hp0 : p ≠ 0 := fun h0 => hpa (by simp [h0])
  have htd : p.natTrailingDegree = (a + n).toNat := by
    refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hpa) ?_
    refine Polynomial.le_natTrailingDegree hp0 fun m hm => ?_
    rw [hcoeff]
    by_contra hne
    have := (h.2.2 _ hne).1
    omega
  have hd : p.natDegree = (b + n).toNat := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hpb)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff]
    by_contra hne
    have := (h.2.2 _ hne).2
    omega
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  set q : ℚ[X] := p.map (Int.castRingHom ℚ) with hq
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hp0
  have hqd : q.natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective hinj p
  have hqtd : q.natTrailingDegree = p.natTrailingDegree := by
    refine le_antisymm ?_ ?_
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [hq, Polynomial.coeff_map]
      have : p.coeff p.natTrailingDegree ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp0
      simpa using this
    · refine Polynomial.le_natTrailingDegree hq0 fun m hm => ?_
      rw [hq, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm]
      simp
  have hX : (RatFunc.X : RatFunc ℚ) ^ n ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hf : toRatFunc f = algebraMap ℚ[X] (RatFunc ℚ) q / RatFunc.X ^ n := by
    rw [eq_div_iff hX, ← toRatFunc_toLaurent, hp, map_mul, toRatFunc_T, zpow_natCast]
  have hq0' : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := by
    simpa using hq0
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]
    exact div_ne_zero hq0' hX
  · rw [hf, maxQDegree_div hq0' hX, maxQDegree_algebraMap, maxQDegree_X_pow, hqtd, htd]
    have : (((a + n).toNat : ℤ) : ℚ) = a + n := by
      rw [Int.toNat_of_nonneg han]
      push_cast
      ring
    have h2 : (((a + n).toNat : ℕ) : ℚ) = a + n := by exact_mod_cast this
    rw [h2]
    ring
  · rw [hf, minQDegree_div hq0' hX, minQDegree_algebraMap, minQDegree_X_pow, hqd, hd]
    have : (((b + n).toNat : ℤ) : ℚ) = b + n := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    have h2 : (((b + n).toNat : ℕ) : ℚ) = b + n := by exact_mod_cast this
    rw [h2]
    ring

end LinkPoly
