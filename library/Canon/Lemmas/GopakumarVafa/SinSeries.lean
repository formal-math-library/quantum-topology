/-
Laurent series of the inverse square of `2 sin (k x / 2)`.
-/
import Canon.AlgebraicGeometry.GromovWitten.GopakumarVafa
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The series `(2 sin (k x / 2)) ^ (-2)`

With `B` the series `x / (e ^ x - 1)` of Bernoulli numbers, `(x / (2 sinh (x / 2))) ^ 2` is
`B - x B'`; on even series the passage from `sinh` to `sin` is `x ^ 2 ↦ -x ^ 2`.  So
`(2 sin (k x / 2)) ^ (-2)` is `∑ |B_2g| / (2 g (2 g - 2)!) (k x) ^ (2 g - 2)`, with the term
`(k x) ^ (-2)` at `g = 0`.

* `GopakumarVafa.coeff_twoSinHalf_zpow_neg_two`: the coefficients of the inverse square of
  `GromovWitten.twoSinHalf k`.
-/

noncomputable section

namespace GopakumarVafa

open PowerSeries Nat GromovWitten
open scoped PowerSeries

/-- The coefficient of `x ^ (2 g - 2)` in `(2 sin (x / 2)) ^ (-2)`, as a Bernoulli number. -/
def doubleSinCoeff (g : ℕ) : ℚ :=
  (-1) ^ g * (1 - 2 * (g : ℚ)) * bernoulli (2 * g) / (2 * g)!

/-- `doubleSinCoeff 0 = 1`. -/
@[simp] theorem doubleSinCoeff_zero : doubleSinCoeff 0 = 1 := by simp [doubleSinCoeff]

/-- The even Bernoulli numbers alternate in sign. -/
theorem neg_one_pow_mul_bernoulli_nonneg {g : ℕ} (hg : g ≠ 0) :
    0 ≤ (-1 : ℚ) ^ (g + 1) * bernoulli (2 * g) := by
  have h := (hasSum_zeta_nat hg).nonneg fun n => by positivity
  rw [show (-1 : ℝ) ^ (g + 1) * 2 ^ (2 * g - 1) * Real.pi ^ (2 * g) * bernoulli (2 * g) / (2 * g)! =
      ((-1 : ℝ) ^ (g + 1) * bernoulli (2 * g)) *
        (2 ^ (2 * g - 1) * Real.pi ^ (2 * g) / (2 * g)!) by ring] at h
  have h' := nonneg_of_mul_nonneg_left h (by positivity)
  exact_mod_cast h'

/-- For `g ≥ 1` the coefficient is `|B_2g| / (2 g (2 g - 2)!)`. -/
theorem doubleSinCoeff_eq_abs {g : ℕ} (hg : g ≠ 0) :
    doubleSinCoeff g = |bernoulli (2 * g)| / (2 * g * (2 * g - 2)! : ℚ) := by
  have h := neg_one_pow_mul_bernoulli_nonneg hg
  have habs : |bernoulli (2 * g)| = (-1 : ℚ) ^ (g + 1) * bernoulli (2 * g) := by
    rw [← abs_of_nonneg h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero hg)
  have hf : ((2 * (k + 1))! : ℚ) = (2 * k + 2) * (2 * k + 1) * ((2 * k)! : ℚ) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, factorial_succ, factorial_succ]
    push_cast; ring
  have : ((2 * k)! : ℚ) ≠ 0 := by positivity
  rw [doubleSinCoeff, habs, hf, show 2 * (k + 1) - 2 = 2 * k by omega]
  push_cast
  field_simp
  ring

/-- The series `h` with `sinh (x / 2) / (x / 2) = h (x ^ 2)`. -/
def halfSinhc : ℚ⟦X⟧ := mk fun j => (4 ^ j * ((2 * j + 1)! : ℚ))⁻¹

/-- The series `p` with `(x / (2 sinh (x / 2))) ^ 2 = p (x ^ 2)`. -/
def halfSinhcInvSq : ℚ⟦X⟧ := mk fun g => (1 - 2 * (g : ℚ)) * bernoulli (2 * g) / (2 * g)!

/-- `x` times `sinh (x / 2) / (x / 2)` is `e ^ (x / 2) - e ^ (-x / 2)`. -/
theorem X_mul_expand_halfSinhc :
    X * expand 2 two_ne_zero halfSinhc =
      rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    simp only [map_sub, coeff_rescale, pow_zero, sub_self, coeff_zero_X_mul]
  | succ m =>
    simp only [coeff_succ_X_mul, coeff_expand, map_sub, coeff_rescale, coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply, halfSinhc, coeff_mk]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [if_pos ⟨j, rfl⟩, Nat.mul_div_cancel_left _ two_pos,
        show (-(1 / 2) : ℚ) ^ (2 * j + 1) = -((1 / 2) ^ (2 * j + 1)) from
          Odd.neg_pow ⟨j, rfl⟩ _,
        pow_succ, pow_mul]
      norm_num
      field_simp
      rw [← mul_pow]
      norm_num
    · rw [if_neg (by omega), Even.neg_pow ⟨j + 1, by ring⟩]
      ring

/-- `x / (e ^ x - 1)` less `x` times its derivative is `p (x ^ 2)`. -/
theorem expand_halfSinhcInvSq :
    expand 2 two_ne_zero halfSinhcInvSq =
      bernoulliPowerSeries ℚ - X * derivative ℚ (bernoulliPowerSeries ℚ) := by
  ext n
  rw [map_sub, bernoulliPowerSeries]
  cases n with
  | zero => simp [coeff_expand, halfSinhcInvSq]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, coeff_expand, halfSinhcInvSq]
    simp only [coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs with hm
    · rw [Nat.mul_div_cancel' hm]
      obtain ⟨j, hj⟩ := hm
      rw [hj, Nat.mul_div_cancel_left _ two_pos]
      have : (m : ℚ) + 1 = 2 * j := by exact_mod_cast hj
      rw [this]
      ring
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · rw [bernoulli_eq_zero_of_odd (Nat.odd_iff.2 (by omega)) (by omega)]
        simp

/-- `p h ^ 2 = 1`. -/
theorem halfSinhcInvSq_mul_sq : halfSinhcInvSq * halfSinhc ^ 2 = 1 := by
  apply Function.LeftInverse.injective (g := fun f : ℚ⟦X⟧ => mk fun j => coeff (2 * j) f)
    (f := expand 2 two_ne_zero) fun f => by ext; simp [coeff_expand]
  rw [map_mul, map_pow, map_one, expand_halfSinhcInvSq]
  set B := bernoulliPowerSeries ℚ
  set E := exp ℚ
  set H := expand 2 two_ne_zero halfSinhc
  set R := rescale (1 / 2 : ℚ) E
  have hB : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hB' : B * E + (E - 1) * derivative ℚ B = 1 := by
    have h := congr_arg (derivative ℚ) hB
    rwa [(derivative ℚ).leibniz, map_sub, (derivative ℚ).map_one_eq_zero, derivative_exp,
      sub_zero, derivative_X, smul_eq_mul, smul_eq_mul] at h
  have hRR : R * R = E := by
    rw [exp_mul_exp_eq_exp_add, add_halves, rescale_one, RingHom.id_apply]
  have hH : X * H * R = E - 1 := by
    rw [X_mul_expand_halfSinhc, sub_mul, hRR, exp_mul_exp_eq_exp_add, neg_add_cancel,
      rescale_zero_apply, ← coeff_zero_eq_constantCoeff_apply]
    simp
  have hne : X * R ≠ 0 := mul_ne_zero X_ne_zero fun h => by
    have := congr_arg (coeff 0) h
    rw [coeff_rescale, coeff_exp] at this
    simp at this
  refine mul_left_cancel₀ (pow_ne_zero 2 hne) ?_
  linear_combination (B - X * derivative ℚ B) * (X * H * R + (E - 1)) * hH +
    (E - 1 - X) * hB - X * (E - 1) * hB' + (X * E) * hB - X ^ 2 * hRR + X * hB

/-- `2 sin (k x / 2) = k x u (x ^ 2)` with `u` the series `h` at `-k ^ 2`. -/
theorem twoSinHalf_eq_halfSinhc (k : ℕ) :
    twoSinHalf k = HahnSeries.single 1 (k : ℚ) *
      ((expand 2 two_ne_zero (rescale (-(k : ℚ) ^ 2) halfSinhc) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  have h : 2 * rescale ((k : ℚ) / 2) (PowerSeries.sin ℚ) =
      C (k : ℚ) * X * expand 2 two_ne_zero (rescale (-(k : ℚ) ^ 2) halfSinhc) := by
    ext n
    rw [two_mul, map_add, coeff_rescale, mul_assoc, coeff_C_mul, PowerSeries.sin, coeff_mk]
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul, coeff_expand]
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · rw [if_neg (by simp), if_pos ⟨j, rfl⟩,
          Nat.mul_div_cancel_left _ two_pos, show (2 * j + 1) / 2 = j by omega, coeff_rescale,
          halfSinhc, coeff_mk, pow_succ, pow_mul, neg_pow ((k : ℚ) ^ 2), div_pow, div_pow]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        norm_num
        field_simp
        ring
      · rw [if_pos ⟨j + 1, by ring⟩, if_neg (by omega)]
        simp
  rw [twoSinHalf, map_ofNat, h, map_mul, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- The inverse square of `2 sin (k x / 2)` is `(k x) ^ (-2)` times the series `p` at `-k ^ 2 x ^ 2`. -/
theorem twoSinHalf_zpow_neg_two {k : ℕ} (hk : k ≠ 0) :
    twoSinHalf k ^ (-2 : ℤ) = HahnSeries.single (-2 : ℤ) ((k : ℚ) ^ (-2 : ℤ)) *
      ((expand 2 two_ne_zero (rescale (-(k : ℚ) ^ 2) halfSinhcInvSq) : ℚ⟦X⟧) :
        LaurentSeries ℚ) := by
  rw [zpow_neg, show twoSinHalf k ^ (2 : ℤ) = twoSinHalf k ^ 2 from zpow_natCast _ 2]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [twoSinHalf_eq_halfSinhc, mul_pow, HahnSeries.single_pow, mul_mul_mul_comm,
    HahnSeries.single_mul_single, ← map_pow, ← map_mul, ← map_pow, ← map_mul, ← map_pow,
    ← map_mul, mul_comm (halfSinhc ^ 2), halfSinhcInvSq_mul_sq, map_one, map_one, map_one,
    mul_one, zpow_neg, show (k : ℚ) ^ (2 : ℤ) = (k : ℚ) ^ 2 from zpow_natCast _ 2,
    mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 hk))]
  norm_num

/-- The coefficient of `x ^ (2 g - 2)` in `(2 sin (k x / 2)) ^ (-2)`. -/
theorem coeff_twoSinHalf_zpow_neg_two {k : ℕ} (hk : k ≠ 0) (g : ℕ) :
    (twoSinHalf k ^ (-2 : ℤ)).coeff (2 * (g : ℤ) - 2) =
      doubleSinCoeff g * (k : ℚ) ^ (2 * (g : ℤ) - 2) := by
  rw [twoSinHalf_zpow_neg_two hk, HahnSeries.coeff_single_mul,
    show 2 * (g : ℤ) - 2 - -2 = ((2 * g : ℕ) : ℤ) by push_cast; ring,
    LaurentSeries.coeff_coe_powerSeries, coeff_expand_mul, coeff_rescale, halfSinhcInvSq, coeff_mk,
    doubleSinCoeff, neg_pow ((k : ℚ) ^ 2), ← pow_mul,
    show 2 * (g : ℤ) - 2 = ((2 * g : ℕ) : ℤ) + -2 by push_cast; ring,
    zpow_add₀ (Nat.cast_ne_zero.2 hk) ((2 * g : ℕ) : ℤ), zpow_natCast]
  ring

end GopakumarVafa
