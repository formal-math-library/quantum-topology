import Canon.Homfly.TwoVariableField
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# The series of `q + q⁻¹` in powers of `q - q⁻¹`

With `z = q - q⁻¹` the square of `q + q⁻¹` is `4 + z²`.  So at `q = 1` the function `q + q⁻¹` is the
series `√(4 + z²)` with constant term `2`, and at `q = -1` it is the opposite series.

## Main definitions and results

* `LMOV.sqrtCoeff`: the coefficients of the series `√(4 + y)`.
* `LMOV.exists_q_add_inv_eq`: the expansion of `q + q⁻¹` at `q = ±1`.
-/

noncomputable section

namespace LMOV

open Homfly Finset

/-- The coefficient of `y ^ g` in the series `√(4 + y)` with constant term `2`. -/
def sqrtCoeff (g : ℕ) : ℚ :=
  2 * ((1 / 4) ^ g * Ring.choose (1 / 2 : ℚ) g)

/-- The constant term. -/
theorem sqrtCoeff_zero : sqrtCoeff 0 = 2 := by
  simp [sqrtCoeff]

/-- The series is a square root of `4 + y`. -/
theorem mk_sqrtCoeff_sq : PowerSeries.mk sqrtCoeff ^ 2 = 4 + PowerSeries.X := by
  have h : PowerSeries.mk sqrtCoeff = PowerSeries.C 2 *
      PowerSeries.rescale (1 / 4 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) := by
    ext g
    simp [sqrtCoeff, PowerSeries.coeff_rescale]
  have h1 : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + PowerSeries.X := by
    rw [← PowerSeries.binomialSeries_add, ← pow_one (1 + PowerSeries.X),
      ← PowerSeries.binomialSeries_nat (R := ℚ)]
    norm_num
  have h2 : (PowerSeries.C (1 / 4 : ℚ)) * 4 = 1 := by
    rw [← map_ofNat PowerSeries.C, ← map_mul]
    norm_num
  rw [h, mul_pow, sq (PowerSeries.rescale _ _), ← map_mul, h1, map_add, map_one,
    PowerSeries.rescale_X, map_ofNat]
  linear_combination PowerSeries.X * h2

/-- The first `G` terms of the series have the square `4 + y` up to order `G`. -/
theorem exists_sq_sum_sqrtCoeff (G : ℕ) : ∃ T : Polynomial ℚ,
    (∑ g ∈ range G, Polynomial.monomial g (sqrtCoeff g)) ^ 2 + Polynomial.X ^ G * T =
      4 + Polynomial.X := by
  set S : Polynomial ℚ := ∑ g ∈ range G, Polynomial.monomial g (sqrtCoeff g) with hS
  have h1 : (PowerSeries.X : PowerSeries ℚ) ^ G ∣ PowerSeries.mk sqrtCoeff - S := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, PowerSeries.coeff_mk, Polynomial.coeff_coe, hS, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_monomial, hd]
  have hd : (Polynomial.X : Polynomial ℚ) ^ G ∣ 4 + Polynomial.X - S ^ 2 := by
    have h2 : ((4 + Polynomial.X - S ^ 2 : Polynomial ℚ) : PowerSeries ℚ) =
        (PowerSeries.mk sqrtCoeff - S) * (PowerSeries.mk sqrtCoeff + S) := by
      rw [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X,
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat]
      linear_combination -mk_sqrtCoeff_sq
    have h3 := h1.mul_right (PowerSeries.mk sqrtCoeff + S)
    rw [← h2, PowerSeries.X_pow_dvd_iff] at h3
    exact Polynomial.X_pow_dvd_iff.2 fun d hd => by rw [← Polynomial.coeff_coe, h3 d hd]
  obtain ⟨T, hT⟩ := hd
  exact ⟨T, by rw [← hT]; ring⟩

/-- A polynomial in `z²` times a power of `q` is a polynomial in `q`, with the constant term as its
value at `q = ±1`. -/
theorem exists_aeval_sq_eq {ε : ℚ} (hε : ε ^ 2 = 1) {z : AQField}
    (hz : z = AQField.q - ((AQField.q⁻¹ : AQFieldˣ) : AQField)) (F : Polynomial ℚ) {n : ℕ}
    (hn : F.natDegree ≤ n) : ∃ h : Polynomial ℚ, h.eval ε = F.coeff 0 ∧
      Polynomial.aeval (AQField.q : AQField) h =
        (AQField.q : AQField) ^ (2 * n) * Polynomial.aeval (z ^ 2) F := by
  refine ⟨∑ i ∈ range (n + 1), Polynomial.C (F.coeff i) *
    ((Polynomial.X ^ 2 - 1) ^ (2 * i) * Polynomial.X ^ (2 * (n - i))), ?_, ?_⟩
  · rw [Polynomial.eval_finsetSum, sum_range_succ', sum_eq_zero]
    · simp [pow_mul, hε]
    · intro i _
      simp [hε]
  · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hn), map_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hz : (AQField.q : AQField) ^ 2 - 1 = z * AQField.q := by
      rw [hz, sub_mul, Units.inv_mul, sq]
    rw [show 2 * n = 2 * i + 2 * (n - i) by omega, pow_add, map_mul, Polynomial.aeval_C, map_mul,
      map_pow, map_pow, map_sub, map_pow, Polynomial.aeval_X, map_one, hz, Algebra.smul_def,
      mul_pow, pow_mul _ 2 i]
    ring

/-- At `q = 1` the function `q + q⁻¹` is the series `√(4 + z²)` in `z = q - q⁻¹` with constant term
`2`, and at `q = -1` it is the opposite series. -/
theorem exists_q_add_inv_eq {ε : ℚ} (hε : ε ^ 2 = 1) {z : AQField}
    (hz : z = AQField.q - ((AQField.q⁻¹ : AQFieldˣ) : AQField)) (G : ℕ) :
    ∃ p r : Polynomial ℚ, r.eval ε ≠ 0 ∧
      (AQField.q + ((AQField.q⁻¹ : AQFieldˣ) : AQField) : AQField) =
        ∑ g ∈ range G, algebraMap ℚ AQField (ε * sqrtCoeff g) * z ^ (2 * g) + z ^ (2 * G) *
          (Polynomial.aeval (AQField.q : AQField) p /
            Polynomial.aeval (AQField.q : AQField) r) := by
  obtain ⟨T, hT⟩ := exists_sq_sum_sqrtCoeff G
  set S : Polynomial ℚ := ∑ g ∈ range G, Polynomial.monomial g (sqrtCoeff g) with hS
  let n := max S.natDegree T.natDegree
  obtain ⟨s, hs, hs'⟩ := exists_aeval_sq_eq hε hz S (le_max_left S.natDegree T.natDegree)
  obtain ⟨t, ht, ht'⟩ := exists_aeval_sq_eq hε hz T (le_max_right S.natDegree T.natDegree)
  let r : Polynomial ℚ :=
    Polynomial.X ^ (2 * n) * (Polynomial.X ^ 2 + 1) + Polynomial.C ε * Polynomial.X * s
  have hr : r.eval ε ≠ 0 := by
    have h0 : S.coeff 0 = if 0 < G then 2 else 0 := by
      simp [hS, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sqrtCoeff_zero]
    have h1 : r.eval ε = 2 + S.coeff 0 := by
      simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, hs, pow_mul, hε, one_pow]
      linear_combination S.coeff 0 * hε
    rw [h1, h0]
    split_ifs <;> norm_num
  refine ⟨Polynomial.X * t, r, hr, ?_⟩
  have hr0 : Polynomial.aeval (AQField.q : AQField) r ≠ 0 := fun e =>
    hr (by rw [AQField.aeval_q_injective (e.trans (map_zero _).symm), Polynomial.eval_zero])
  have hsum : ∑ g ∈ range G, algebraMap ℚ AQField (ε * sqrtCoeff g) * z ^ (2 * g) =
      algebraMap ℚ AQField ε * Polynomial.aeval (z ^ 2) S := by
    rw [hS, map_sum, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Polynomial.aeval_monomial, map_mul, pow_mul, mul_assoc]
  have hT' := congrArg (Polynomial.aeval (z ^ 2)) hT
  have hε' : algebraMap ℚ AQField ε ^ 2 = 1 := by rw [← map_pow, hε, map_one]
  have hq : (AQField.q : AQField) * ((AQField.q⁻¹ : AQFieldˣ) : AQField) = 1 := Units.mul_inv _
  rw [map_add, map_pow, map_mul, map_pow, Polynomial.aeval_X, map_add, map_ofNat,
    Polynomial.aeval_X] at hT'
  rw [hsum, ← sub_eq_iff_eq_add', ← mul_div_assoc, eq_div_iff hr0]
  simp only [r, map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C, hs',
    ht']
  have hw : ((AQField.q : AQField) + ((AQField.q⁻¹ : AQFieldˣ) : AQField)) ^ 2 = 4 + z ^ 2 := by
    rw [hz]
    linear_combination 4 * hq
  have hq' : (AQField.q : AQField) ^ 2 + 1 =
      AQField.q * (AQField.q + ((AQField.q⁻¹ : AQFieldˣ) : AQField)) := by
    linear_combination -hq
  rw [hq']
  linear_combination (AQField.q : AQField) ^ (2 * n + 1) *
    (hw - hT' - Polynomial.aeval (z ^ 2) S ^ 2 * hε')

end LMOV
