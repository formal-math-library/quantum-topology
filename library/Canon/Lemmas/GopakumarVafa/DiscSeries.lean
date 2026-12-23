/-
The series of the framed vertex with one row of length `d`.
-/
import Canon.Lemmas.GopakumarVafa.SinSeries

/-!
# The framed disc series

With `S(x) = sinh (x / 2) / (x / 2)` the framed vertex with a single part `d` at framing `τ` is,
up to `1 / (d ^ 2 x)` and the prefactor `∏ (d τ + a) / a`, the series
`S(d x)⁻¹ ∏_{a = 1}^{d-1} S((d τ + a) x) / S(a x)`.  Its logarithmic derivative is a sum of powers
of arithmetic progressions, so each coefficient is a polynomial in `d`, divisible by `d ^ 2` above
degree zero, and in degree `2 g ≥ 4` its coefficient of `d ^ 3` is a product of two Bernoulli
numbers.

* `GopakumarVafa.discSeries τ d`: the series.
* `GopakumarVafa.coeff_discSeries`: its coefficients are the polynomials `discPoly τ n` at `d`.
* `GopakumarVafa.sq_dvd_discPoly`, `GopakumarVafa.coeff_three_discPoly`: their low coefficients.
* `GopakumarVafa.discSeries_framing_zero`: at framing `0` it is `S(d x)⁻¹`.
-/

noncomputable section

namespace GopakumarVafa

open PowerSeries Finset
open scoped PowerSeries Nat

/-- The series `sinh (x / 2) / (x / 2)`. -/
def sinhcSeries : ℚ⟦X⟧ := expand 2 two_ne_zero halfSinhc

/-- The coefficient of `x ^ n` in `(x / 2) coth (x / 2) - 1`. -/
def sinhcLogCoeff (n : ℕ) : ℚ := if n ≠ 0 ∧ Even n then bernoulli n / n ! else 0

theorem constantCoeff_sinhcSeries : constantCoeff sinhcSeries = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sinhcSeries, coeff_expand, if_pos (dvd_zero 2)]
  simp [halfSinhc]

/-- The derivative of a rescaled series. -/
theorem derivative_rescale {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    derivative R (rescale c f) = C c * rescale c (derivative R f) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, coeff_C_mul, pow_succ]
  ring

/-- The logarithmic derivative of `sinh (x / 2) / (x / 2)`. -/
theorem X_mul_derivative_sinhcSeries :
    X * derivative ℚ sinhcSeries = sinhcSeries * mk sinhcLogCoeff := by
  have hM : mk sinhcLogCoeff = bernoulliPowerSeries ℚ + C (1 / 2 : ℚ) * X - 1 := by
    ext n
    simp only [coeff_mk, map_sub, map_add, bernoulliPowerSeries, coeff_C_mul, coeff_X, coeff_one,
      Algebra.algebraMap_self, RingHom.id_apply, sinhcLogCoeff]
    rcases Nat.lt_trichotomy n 1 with h | rfl | h
    · obtain rfl : n = 0 := by omega
      simp
    · norm_num
    · rcases Nat.even_or_odd n with he | ho
      · rw [if_pos ⟨by omega, he⟩, if_neg (by omega), if_neg (by omega)]
        simp
      · rw [if_neg fun hh => (Nat.not_even_iff_odd.2 ho) hh.2, bernoulli_eq_zero_of_odd ho h,
          if_neg (by omega), if_neg (by omega)]
        simp
  set B := bernoulliPowerSeries ℚ
  set E := exp ℚ
  set c := C (1 / 2 : ℚ) with hcdef
  set R := rescale (1 / 2 : ℚ) E
  set R' := rescale (-(1 / 2) : ℚ) E
  have hXH : X * sinhcSeries = R - R' := X_mul_expand_halfSinhc
  have hB : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hRR : R * R = E := by
    rw [exp_mul_exp_eq_exp_add, add_halves, rescale_one, RingHom.id_apply]
  have hRR' : R * R' = 1 := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply, constantCoeff_exp, map_one]
  have hH : X * sinhcSeries * R = E - 1 := by
    rw [hXH, sub_mul, hRR, mul_comm R', hRR']
  have hD : sinhcSeries + X * derivative ℚ sinhcSeries = c * (R + R') := by
    have h := congr_arg (derivative ℚ) hXH
    rw [(derivative ℚ).leibniz, derivative_X, map_sub, derivative_rescale, derivative_rescale,
      derivative_exp, smul_eq_mul, smul_eq_mul, mul_one, map_neg] at h
    rw [← hcdef] at h
    linear_combination h
  have hc2 : c + c = 1 := by rw [hcdef, ← map_add, add_halves, map_one]
  rw [hM]
  have hne : X * R ≠ 0 := mul_ne_zero X_ne_zero fun h => by
    have := congr_arg (coeff 0) h
    rw [coeff_rescale, coeff_exp] at this
    simp at this
  refine mul_left_cancel₀ hne ?_
  linear_combination X * R * hD + c * X * hRR + c * X * hRR' - (B + c * X) * hH - hB + X * hc2

section Euler

variable {R : Type*} [CommRing R]

/-- Logarithmic derivatives add over products. -/
theorem X_mul_derivative_mul {f g m k : R⟦X⟧} (hf : X * derivative R f = f * m)
    (hg : X * derivative R g = g * k) :
    X * derivative R (f * g) = f * g * (m + k) := by
  rw [(derivative R).leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination f * hg + g * hf

/-- Logarithmic derivatives add over finite products. -/
theorem X_mul_derivative_prod {ι : Type*} (s : Finset ι) {f m : ι → R⟦X⟧}
    (h : ∀ i ∈ s, X * derivative R (f i) = f i * m i) :
    X * derivative R (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(derivative R).map_one_eq_zero]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact X_mul_derivative_mul (h a (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Logarithmic derivatives of inverse series are opposite. -/
theorem X_mul_derivative_of_mul_eq_one {f g m : R⟦X⟧} (hfg : f * g = 1)
    (hf : X * derivative R f = f * m) : X * derivative R g = g * -m := by
  have h := congr_arg (fun s => g * (X * derivative R s)) hfg
  simp only [(derivative R).leibniz, (derivative R).map_one_eq_zero, smul_eq_mul, mul_zero] at h
  linear_combination h - g * g * hf - (X * derivative R g + g * m) * hfg

/-- Logarithmic derivatives commute with rescaling. -/
theorem X_mul_derivative_rescale {f m : R⟦X⟧} (c : R) (hf : X * derivative R f = f * m) :
    X * derivative R (rescale c f) = rescale c f * rescale c m := by
  rw [← map_mul, ← hf, derivative_rescale, map_mul, rescale_X]
  ring

end Euler

variable {R : Type*} [CommRing R] [Algebra ℚ R]

variable (R) in
/-- `sinh (x / 2) / (x / 2)` over a `ℚ`-algebra. -/
def sinhc : R⟦X⟧ := sinhcSeries.map (algebraMap ℚ R)

variable (R) in
/-- `(x / 2) / sinh (x / 2)` over a `ℚ`-algebra. -/
def sinhcInv : R⟦X⟧ := sinhcSeries⁻¹.map (algebraMap ℚ R)

theorem sinhc_mul_sinhcInv : sinhc R * sinhcInv R = 1 := by
  rw [sinhc, sinhcInv, ← map_mul, PowerSeries.mul_inv_cancel _
    (by rw [constantCoeff_sinhcSeries]; exact one_ne_zero), map_one]

theorem constantCoeff_sinhcInv : constantCoeff (sinhcInv R) = 1 := by
  have h := congr_arg (constantCoeff (R := R)) (sinhc_mul_sinhcInv (R := R))
  rw [map_mul, map_one, sinhc, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_sinhcSeries, map_one, one_mul] at h
  exact h

theorem constantCoeff_sinhc : constantCoeff (sinhc R) = 1 := by
  rw [sinhc, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_sinhcSeries, map_one]

theorem X_mul_derivative_sinhc :
    X * derivative R (sinhc R) = sinhc R * mk fun n => algebraMap ℚ R (sinhcLogCoeff n) := by
  have hd : derivative R (sinhc R) = (derivative ℚ sinhcSeries).map (algebraMap ℚ R) := by
    ext n
    simp [sinhc, coeff_derivative]
  have h := congr_arg (PowerSeries.map (algebraMap ℚ R)) X_mul_derivative_sinhcSeries
  rw [map_mul, map_mul, PowerSeries.map_X, ← hd] at h
  rw [h]
  congr 1

/-- The framed disc series `S(d x)⁻¹ ∏_{a = 1}^{d-1} S((d τ + a) x) / S(a x)`. -/
def discSeries (τ : R) (d : ℕ) : R⟦X⟧ :=
  rescale (d : R) (sinhcInv R) *
    ∏ a ∈ Ico 1 d, rescale ((d : R) * τ + (a : R)) (sinhc R) * rescale (a : R) (sinhcInv R)

/-- At framing `0` the disc series is `S(d x)⁻¹`. -/
theorem discSeries_framing_zero (d : ℕ) :
    discSeries (0 : R) d = rescale (d : R) (sinhcInv R) := by
  rw [discSeries, prod_eq_one, mul_one]
  intro a _
  rw [mul_zero, zero_add, ← map_mul, sinhc_mul_sinhcInv, map_one]

/-- The disc series begins with `1`. -/
theorem constantCoeff_discSeries (τ : R) (d : ℕ) : constantCoeff (discSeries τ d) = 1 := by
  have h : ∀ (c : R) (f : R⟦X⟧), constantCoeff (rescale c f) = constantCoeff f := fun c f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply]
  rw [discSeries, map_mul, map_prod, h, constantCoeff_sinhcInv, one_mul]
  exact prod_eq_one fun a _ => by
    rw [map_mul, h, h, constantCoeff_sinhc, constantCoeff_sinhcInv, one_mul]

/-- The logarithmic derivative of the disc series. -/
theorem X_mul_derivative_discSeries (τ : R) (d : ℕ) :
    X * derivative R (discSeries τ d) = discSeries τ d * mk fun n => algebraMap ℚ R (sinhcLogCoeff n)
      * (∑ a ∈ Ico 1 d, (((d : R) * τ + (a : R)) ^ n - (a : R) ^ n) - (d : R) ^ n) := by
  have hi := X_mul_derivative_of_mul_eq_one (sinhc_mul_sinhcInv (R := R)) X_mul_derivative_sinhc
  rw [discSeries, X_mul_derivative_mul (X_mul_derivative_rescale (d : R) hi)
    (X_mul_derivative_prod _ fun a _ => X_mul_derivative_mul
      (X_mul_derivative_rescale _ X_mul_derivative_sinhc) (X_mul_derivative_rescale _ hi))]
  congr 1
  ext n
  simp only [map_add, map_sum, coeff_rescale, map_neg, coeff_mk, mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [sum_add_distrib, sum_neg_distrib]
  simp only [mul_comm (algebraMap ℚ R (sinhcLogCoeff n))]
  ring

/-- The sum of the `p`-th powers below `D`, as a polynomial in `D`. -/
def powerSumPoly (R : Type*) [CommRing R] [Algebra ℚ R] (p : ℕ) : Polynomial R :=
  ∑ i ∈ range (p + 1),
    Polynomial.C (algebraMap ℚ R (bernoulli i * ((p + 1).choose i) / (p + 1))) *
      Polynomial.X ^ (p + 1 - i)

theorem eval_powerSumPoly (p d : ℕ) :
    (powerSumPoly R p).eval (d : R) = ∑ a ∈ range d, (a : R) ^ p := by
  have h := congr_arg (algebraMap ℚ R) (sum_range_pow d p)
  simp only [map_sum, map_pow, map_natCast] at h
  rw [h, powerSumPoly, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ←
    map_natCast (algebraMap ℚ R) d, ← map_pow, ← map_mul]
  congr 1
  ring

/-- The coefficient of `x ^ n` of the logarithmic derivative of the disc series, as a polynomial
in the length of the row. -/
def discLogPoly (τ : R) (n : ℕ) : Polynomial R :=
  Polynomial.C (algebraMap ℚ R (sinhcLogCoeff n)) *
    (∑ j ∈ Ico 1 (n + 1), Polynomial.C ((n.choose j : R) * τ ^ j) * Polynomial.X ^ j *
        powerSumPoly R (n - j) -
      Polynomial.C (τ ^ n + 1) * Polynomial.X ^ n)

/-- The coefficient of `x ^ n` of the disc series, as a polynomial in the length of the row. -/
def discPoly (τ : R) : ℕ → Polynomial R
  | 0 => 1
  | n + 1 => Polynomial.C (algebraMap ℚ R ((n : ℚ) + 1)⁻¹) *
      ∑ i : Fin (n + 1), discPoly τ i * discLogPoly τ (n + 1 - i)

theorem sinhcLogCoeff_zero : sinhcLogCoeff 0 = 0 := by simp [sinhcLogCoeff]

/-- The value at `d` of the logarithmic coefficient polynomial. -/
theorem eval_discLogPoly (τ : R) (n d : ℕ) :
    (discLogPoly τ n).eval (d : R) = algebraMap ℚ R (sinhcLogCoeff n) *
      (∑ a ∈ Ico 1 d, (((d : R) * τ + (a : R)) ^ n - (a : R) ^ n) - (d : R) ^ n) := by
  rw [discLogPoly, Polynomial.eval_mul, Polynomial.eval_C]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [sinhcLogCoeff_zero, map_zero, zero_mul, zero_mul]
  congr 1
  rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eval_powerSumPoly]
  have hexp : ∀ a : ℕ, ((d : R) * τ + (a : R)) ^ n - (a : R) ^ n =
      ∑ j ∈ Ico 1 (n + 1), (n.choose j : R) * τ ^ j * (d : R) ^ j * (a : R) ^ (n - j) := fun a => by
    rw [add_pow, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      zero_add, add_sub_cancel_left]
    exact sum_congr rfl fun j _ => by ring
  simp only [Finset.mul_sum]
  rw [sum_comm, sum_congr rfl fun a _ => (hexp a).symm]
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [zero_pow hn]
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hd]
    simp only [Nat.cast_zero, add_zero, zero_pow hn, sub_zero, zero_add]
    ring

/-- **Polynomiality.** The coefficient of `x ^ n` of the disc series is `discPoly τ n` at `d`. -/
theorem coeff_discSeries (τ : R) (n d : ℕ) :
    coeff n (discSeries τ d) = (discPoly τ n).eval (d : R) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_discSeries, discPoly,
        Polynomial.eval_one]
    | succ n =>
      have h := congr_arg (coeff (n + 1)) (X_mul_derivative_discSeries τ d)
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (discSeries τ d) * coeff j (mk fun n => algebraMap ℚ R
            (sinhcLogCoeff n) * (∑ a ∈ Ico 1 d, (((d : R) * τ + (a : R)) ^ n - (a : R) ^ n) -
              (d : R) ^ n))),
        sum_range_succ] at h
      simp only [coeff_mk, ← eval_discLogPoly, Nat.sub_self] at h
      rw [show (discLogPoly τ 0).eval (d : R) = 0 by simp [discLogPoly, sinhcLogCoeff_zero],
        mul_zero, add_zero] at h
      rw [discPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Fin.sum_univ_eq_sum_range (fun i => (discPoly τ i * discLogPoly τ (n + 1 - i)).eval (d : R)),
        sum_congr rfl fun i hi => show (discPoly τ i * discLogPoly τ (n + 1 - i)).eval (d : R) =
            coeff i (discSeries τ d) * (discLogPoly τ (n + 1 - i)).eval (d : R) by
          rw [Polynomial.eval_mul, ih i (mem_range.1 hi)],
        ← h, show (n : R) + 1 = algebraMap ℚ R ((n : ℚ) + 1) by simp, mul_left_comm, ← map_mul,
        inv_mul_cancel₀ (n.cast_add_one_pos).ne', map_one, mul_one]

/-- The power sums have no constant term. -/
theorem X_dvd_powerSumPoly (p : ℕ) : Polynomial.X ∣ powerSumPoly R p :=
  Finset.dvd_sum fun i hi => Dvd.dvd.mul_left
    (dvd_pow_self _ (by have := mem_range.1 hi; omega)) _

theorem sq_dvd_discLogPoly (τ : R) (n : ℕ) : Polynomial.X ^ 2 ∣ discLogPoly τ n := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [discLogPoly, show sinhcLogCoeff n = 0 by interval_cases n <;> simp [sinhcLogCoeff]]
    simp
  refine Dvd.dvd.mul_left (dvd_sub (Finset.dvd_sum fun j hj => ?_) ?_) _
  · rw [pow_two]
    exact mul_dvd_mul (Dvd.dvd.mul_left (dvd_pow_self _ (by have := mem_Ico.1 hj; omega)) _)
      (X_dvd_powerSumPoly _)
  · exact Dvd.dvd.mul_left (pow_dvd_pow _ hn) _

/-- Above degree zero the coefficients are divisible by the square of the length of the row. -/
theorem sq_dvd_discPoly (τ : R) {n : ℕ} (hn : n ≠ 0) : Polynomial.X ^ 2 ∣ discPoly τ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, discPoly]
  exact Dvd.dvd.mul_left (Finset.dvd_sum fun i _ => (sq_dvd_discLogPoly τ _).mul_left _) _

/-- Below the fourth power only the logarithmic coefficient contributes. -/
theorem coeff_discPoly_of_lt (τ : R) (n : ℕ) {k : ℕ} (hk : k < 4) :
    (discPoly τ (n + 1)).coeff k =
      algebraMap ℚ R ((n : ℚ) + 1)⁻¹ * (discLogPoly τ (n + 1)).coeff k := by
  rw [discPoly, Polynomial.coeff_C_mul, Fin.sum_univ_succ, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  congr 1
  rw [sum_eq_zero, add_zero]
  · simp [discPoly]
  · intro i _
    obtain ⟨q, hq⟩ := mul_dvd_mul (sq_dvd_discPoly τ (n := (i.succ : Fin (n + 1))) (by simp))
      (sq_dvd_discLogPoly τ (n + 1 - (i.succ : Fin (n + 1))))
    rw [hq, ← pow_add, Polynomial.coeff_X_pow_mul', if_neg (by omega)]

/-- The linear coefficient of a sum of powers is a Bernoulli number. -/
theorem coeff_one_powerSumPoly (p : ℕ) :
    (powerSumPoly R p).coeff 1 = algebraMap ℚ R (bernoulli p) := by
  rw [powerSumPoly, Polynomial.finsetSum_coeff, sum_eq_single p]
  · rw [show p + 1 - p = 1 by omega, pow_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, Nat.choose_succ_self_right]
    congr 1
    push_cast
    field_simp
  · intro i hi hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by have := mem_range.1 hi; omega),
      mul_zero]
  · exact fun h => absurd (mem_range.2 p.lt_succ_self) h

/-- The quadratic coefficient of a sum of powers is a multiple of a Bernoulli number. -/
theorem coeff_two_powerSumPoly (p : ℕ) :
    (powerSumPoly R (p + 1)).coeff 2 = algebraMap ℚ R (((p : ℚ) + 1) / 2 * bernoulli p) := by
  rw [powerSumPoly, Polynomial.finsetSum_coeff, sum_eq_single p]
  · rw [show p + 1 + 1 - p = 2 by omega, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
      mul_one]
    congr 1
    rw [← Nat.choose_symm (show p ≤ p + 1 + 1 by omega), show p + 1 + 1 - p = 2 by omega,
      Nat.cast_choose_two]
    push_cast
    field_simp
    ring
  · intro i hi hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by have := mem_range.1 hi; omega),
      mul_zero]
  · exact fun h => absurd (mem_range.2 (by omega)) h

/-- In degree `2 g ≥ 4` the coefficient of `d ^ 2` vanishes. -/
theorem coeff_two_discPoly (τ : R) {g : ℕ} (hg : 2 ≤ g) : (discPoly τ (2 * g)).coeff 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  rw [show 2 * (k + 2) = 2 * k + 3 + 1 by ring, coeff_discPoly_of_lt τ _ (by norm_num),
    discLogPoly, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero, sub_zero,
    sum_eq_single 1, mul_assoc, Polynomial.coeff_C_mul, pow_one τ, pow_one Polynomial.X,
    Polynomial.coeff_X_mul,
    coeff_one_powerSumPoly, bernoulli_eq_zero_of_odd ⟨k + 1, by omega⟩ (by omega)]
  · simp
  · intro j hj hne
    obtain ⟨q, hq⟩ := X_dvd_powerSumPoly (R := R) (2 * k + 3 + 1 - j)
    rw [mul_assoc, Polynomial.coeff_C_mul, hq, ← mul_assoc, ← pow_succ,
      Polynomial.coeff_X_pow_mul', if_neg (by have := mem_Ico.1 hj; omega), mul_zero]
  · exact fun h => absurd (mem_Ico.2 ⟨le_rfl, by omega⟩) h

/-- **The coefficient of `d ^ 3`** in degree `2 g ≥ 4`. -/
theorem coeff_three_discPoly (τ : R) {g : ℕ} (hg : 2 ≤ g) :
    (discPoly τ (2 * g)).coeff 3 = algebraMap ℚ R
      (bernoulli (2 * g) * bernoulli (2 * g - 2) / (4 * g * (2 * g - 2)! : ℚ)) * (τ + τ ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  have hM : sinhcLogCoeff (2 * k + 3 + 1) = bernoulli (2 * k + 4) / (2 * k + 4)! := by
    rw [sinhcLogCoeff, if_pos ⟨by omega, ⟨k + 2, by ring⟩⟩]
  have hsub : (Ico 1 (2 * k + 3 + 1 + 1)) ⊇ {1, 2} := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Ico]
    omega
  rw [show 2 * (k + 2) = 2 * k + 3 + 1 by ring, coeff_discPoly_of_lt τ _ (by norm_num),
    discLogPoly, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero, sub_zero,
    ← sum_subset hsub ?_, sum_pair (by norm_num), mul_assoc, Polynomial.coeff_C_mul,
    pow_one τ, pow_one Polynomial.X, Polynomial.coeff_X_mul,
    mul_assoc (Polynomial.C _), Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', if_pos (by norm_num), show 3 - 2 = 1 from rfl,
    show 2 * k + 3 + 1 - 1 = 2 * k + 2 + 1 by omega, coeff_two_powerSumPoly,
    coeff_one_powerSumPoly, show 2 * k + 3 + 1 - 2 = 2 * k + 2 by omega, hM,
    show 2 * k + 2 + 1 + 1 = 2 * k + 4 by omega, Nat.choose_one_right]
  · have h4 : ((2 * k + 4)! : ℚ) = (2 * k + 4) * (2 * k + 3) * ((2 * k + 2)! : ℚ) := by
      rw [show 2 * k + 4 = 2 * k + 2 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hc : (((2 * k + 4).choose 2 : ℕ) : ℚ) = (2 * k + 4) * (2 * k + 3) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [← map_natCast (algebraMap ℚ R) ((2 * k + 4).choose 2), hc,
      ← map_natCast (algebraMap ℚ R) (2 * k + 4)]
    have hfac : ((2 * k + 2)! : ℚ) ≠ 0 := by positivity
    rw [h4]
    calc _ = algebraMap ℚ R (((((2 * k + 3 : ℕ) : ℚ) + 1)⁻¹ *
            (bernoulli (2 * k + 4) / ((2 * k + 4) * (2 * k + 3) * ((2 * k + 2)! : ℚ)))) *
            ((2 * k + 4) * (2 * k + 3) / 2 * bernoulli (2 * k + 2))) * (τ + τ ^ 2) := by
          simp only [map_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_add, map_ofNat]
          have e : algebraMap ℚ R ((2 * (k : ℚ) + 2 + 1) / 2) * algebraMap ℚ R (2 * k + 4) =
              algebraMap ℚ R ((2 * k + 4) * (2 * k + 3) / 2) := by
            rw [← map_mul]; congr 1; ring
          simp only [map_mul, map_add, map_ofNat, map_natCast] at e ⊢
          linear_combination (τ * algebraMap ℚ R (bernoulli (2 * k + 2))) *
            (algebraMap ℚ R (2 * (k : ℚ) + 3 + 1)⁻¹ *
              algebraMap ℚ R (bernoulli (2 * k + 4) /
                ((2 * k + 4) * (2 * k + 3) * ((2 * k + 2)! : ℚ)))) * e
      _ = _ := by
          congr 2
          push_cast
          field_simp
          ring
  · intro j hj hne
    obtain ⟨q, hq⟩ := X_dvd_powerSumPoly (R := R) (2 * k + 3 + 1 - j)
    simp only [mem_insert, mem_singleton, not_or] at hne
    rw [mul_assoc, Polynomial.coeff_C_mul, hq, ← mul_assoc, ← pow_succ,
      Polynomial.coeff_X_pow_mul', if_neg (by have := mem_Ico.1 hj; omega), mul_zero]

end GopakumarVafa
