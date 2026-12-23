/-
Finite sums of products of two cotangents and a cosine.
-/
import Canon.Lemmas.Checks.DedekindSymbol

/-!
# Sums of products of two cotangents and a cosine

The cotangent formula for the Dedekind sum with a cosine as a third factor: the sum is a sum of
products of two sawtooth functions that are shifted against each other.

## Main results

* `Published3.sum_cot_mul_cot_mul_cos`: the sum with a cosine.
* `Published3.sum_cot_mul_cot_mul_sin_sq`: the sum with the square of a sine.
-/

namespace Published3

open Finset Complex

open scoped Real

open Checks.DedekindSymbol (cot_eq_sum sum_sawtooth dedekindSum_eq_sum_cot)

/-- The cotangent formula with a cosine: the second sawtooth function is shifted. -/
theorem sum_cot_mul_cot_mul_cos {h : ℤ} {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h (k : ℤ)) (m : ℤ) :
    ∑ r ∈ Ico 1 k, Real.cot (r * π / k) * Real.cot (r * h * π / k) * Real.cos (2 * r * m * π / k) =
      4 * k * ((∑ s ∈ range k, Int.sawtooth ((s : ℚ) / k) *
        Int.sawtooth (((h * s + m : ℤ) : ℚ) / k) : ℚ) : ℝ) := by
  set ζ : ℂ := exp (2 * π * I / k) with hζdef
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  set a : ℕ → ℂ := fun r => ((Int.sawtooth ((r : ℚ) / k) : ℚ) : ℂ) with ha
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcot : ∀ n ∈ Ico 1 k,
      ((Real.cot (n * π / k) * Real.cot (n * h * π / k) : ℝ) : ℂ) * ζ ^ ((n : ℤ) * m) =
        -4 * ((∑ r ∈ range k, a r * (ζ ^ (n : ℤ)) ^ r) *
          ∑ s ∈ range k, a s * (ζ ^ ((n : ℤ) * h)) ^ s) * ζ ^ ((n : ℤ) * m) := by
    intro n hn
    obtain ⟨hn1, hnk⟩ := mem_Ico.1 hn
    have hd : ¬ (k : ℤ) ∣ n := fun hd => by
      have := Int.le_of_dvd (by exact_mod_cast hn1) hd
      omega
    have hd' : ¬ (k : ℤ) ∣ n * h := fun h' => hd (hhk.symm.dvd_of_dvd_mul_right h')
    have e1 := cot_eq_sum hk hd
    have e2 := cot_eq_sum hk hd'
    push_cast at e1 e2 ⊢
    rw [e1, e2]
    linear_combination (4 * (∑ r ∈ range k, a r * (ζ ^ (n : ℤ)) ^ r) *
      (∑ s ∈ range k, a s * (ζ ^ ((n : ℤ) * h)) ^ s) * ζ ^ ((n : ℤ) * m)) * I_sq
  have horth : ∀ l : ℤ, ∑ n ∈ range k, (ζ ^ l) ^ n = if (k : ℤ) ∣ l then (k : ℂ) else 0 := by
    intro l
    split_ifs with hl
    · simp [(hζ.zpow_eq_one_iff_dvd l).2 hl]
    · have h1 : ζ ^ l ≠ 1 := fun h1 => hl ((hζ.zpow_eq_one_iff_dvd l).1 h1)
      rw [geom_sum_eq h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hζ.pow_eq_one, one_zpow, sub_self, zero_div]
  have hzero : ∑ r ∈ range k, a r = 0 := by
    have := sum_sawtooth k
    rw [ha, ← Rat.cast_sum, this, Rat.cast_zero]
  have hfull : ∑ n ∈ range k, (∑ r ∈ range k, a r * (ζ ^ (n : ℤ)) ^ r) *
      (∑ s ∈ range k, a s * (ζ ^ ((n : ℤ) * h)) ^ s) * ζ ^ ((n : ℤ) * m) =
        -(k * ((∑ s ∈ range k, Int.sawtooth ((s : ℚ) / k) *
          Int.sawtooth (((h * s + m : ℤ) : ℚ) / k) : ℚ) : ℂ)) := by
    have hre : ∀ n ∈ range k, (∑ r ∈ range k, a r * (ζ ^ (n : ℤ)) ^ r) *
        (∑ s ∈ range k, a s * (ζ ^ ((n : ℤ) * h)) ^ s) * ζ ^ ((n : ℤ) * m) =
        ∑ s ∈ range k, ∑ r ∈ range k, a s * a r * (ζ ^ ((r : ℤ) + (h * s + m))) ^ n := by
      intro n _
      rw [sum_mul_sum, sum_comm, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun r _ => ?_
      have : (ζ ^ ((r : ℤ) + (h * s + m))) ^ n =
          (ζ ^ (n : ℤ)) ^ r * (ζ ^ ((n : ℤ) * h)) ^ s * ζ ^ ((n : ℤ) * m) := by
        simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hζ0]
        congr 1
        ring
      rw [this]
      ring
    rw [sum_congr rfl hre, sum_comm]
    have hs : ∀ s ∈ range k, ∑ n ∈ range k, ∑ r ∈ range k,
        a s * a r * (ζ ^ ((r : ℤ) + (h * s + m))) ^ n =
        -k * ((Int.sawtooth ((s : ℚ) / k) * Int.sawtooth (((h * s + m : ℤ) : ℚ) / k) : ℚ) :
          ℂ) := by
      intro s _
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, (r₀ : ℤ) = -(h * s + m) % k :=
        ⟨(-(h * s + m) % k).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
      have hlt : r₀ < k := by
        have := Int.emod_lt_of_pos (-(h * s + m)) (show (0 : ℤ) < k by exact_mod_cast hk)
        omega
      have hmod : (r₀ : ℤ) ≡ -(h * s + m) [ZMOD k] := by rw [hr₀]; exact Int.mod_modEq _ _
      have hdvd : ∀ r ∈ range k, ((k : ℤ) ∣ r + (h * s + m) ↔ r = r₀) := by
        intro r hr
        have hrk := mem_range.1 hr
        constructor
        · intro hd
          have h1 : (r : ℤ) ≡ r₀ [ZMOD k] := by
            refine Int.ModEq.trans ?_ hmod.symm
            exact (Int.modEq_iff_dvd.2 (by
              have : r - -(h * s + m) = r + (h * s + m) := by ring
              rw [this]; exact hd)).symm
          have := Int.ModEq.eq h1
          rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
            at this
          exact_mod_cast this
        · rintro rfl
          have := hmod.symm.dvd
          rwa [show (r : ℤ) - -(h * s + m) = r + (h * s + m) by ring] at this
      have hneg (x : ℚ) : Int.sawtooth (-x) = -Int.sawtooth x := by
        by_cases hx : Int.fract x = 0
        · simp [Int.sawtooth, hx, Int.fract_neg_eq_zero]
        · rw [Int.sawtooth, Int.sawtooth, if_neg hx, if_neg fun h => hx (Int.fract_neg_eq_zero.1 h),
            Int.fract_neg hx]
          ring
      have hsaw : Int.sawtooth ((r₀ : ℚ) / k) = -Int.sawtooth (((h * s + m : ℤ) : ℚ) / k) := by
        have := Int.sawtooth_intCast_div_eq_of_modEq hk.ne' hmod
        rwa [Int.cast_natCast, Int.cast_neg, neg_div, hneg] at this
      rw [sum_comm, sum_eq_single_of_mem r₀ (mem_range.2 hlt)]
      · rw [← mul_sum, horth, if_pos ((hdvd r₀ (mem_range.2 hlt)).2 rfl), ha]
        simp only [hsaw]
        push_cast
        ring
      · intro r hr hne
        rw [← mul_sum, horth, if_neg (fun hd => hne ((hdvd r hr).1 hd)), mul_zero]
    rw [sum_congr rfl hs, ← mul_sum, Rat.cast_sum, neg_mul]
  rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hk, Nat.Ico_zero_eq_range] at hfull
  simp only [Nat.cast_zero, zpow_zero, one_pow, mul_one, hzero, zero_mul, zero_add] at hfull
  have hsum : ∑ r ∈ Ico 1 k, ((Real.cot (r * π / k) * Real.cot (r * h * π / k) : ℝ) : ℂ) *
      ζ ^ ((r : ℤ) * m) = 4 * k * ((∑ s ∈ range k, Int.sawtooth ((s : ℚ) / k) *
          Int.sawtooth (((h * s + m : ℤ) : ℚ) / k) : ℚ) : ℂ) := by
    rw [sum_congr rfl hcot]
    simp only [mul_assoc (-4 : ℂ)]
    rw [← mul_sum, hfull]
    ring
  have hre := congrArg Complex.re hsum
  have e (r : ℕ) : (ζ ^ ((r : ℤ) * m)).re = Real.cos (2 * r * m * π / k) := by
    have h1 : (((r : ℤ) * m : ℤ) : ℂ) * (2 * π * I / k) = ((2 * r * m * π / k : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [hζdef, ← Complex.exp_int_mul, h1, Complex.exp_ofReal_mul_I_re]
  rw [re_sum] at hre
  simp only [re_ofReal_mul, e] at hre
  rw [hre, ← Complex.ofReal_re (4 * k * _)]
  push_cast
  rfl

/-- The cotangent formula with the square of a sine: a difference of two sums of products of
sawtooth functions. -/
theorem sum_cot_mul_cot_mul_sin_sq {h : ℤ} {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h (k : ℤ)) (m : ℤ) :
    ∑ r ∈ Ico 1 k, Real.cot (r * π / k) * Real.cot (r * h * π / k) * Real.sin (r * m * π / k) ^ 2 =
      2 * k * ((dedekindSum h k - ∑ s ∈ range k, Int.sawtooth ((s : ℚ) / k) *
        Int.sawtooth (((h * s + m : ℤ) : ℚ) / k) : ℚ) : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 := sum_cot_mul_cot_mul_cos hk hhk m
  have h2 := dedekindSum_eq_sum_cot hk hhk
  rw [one_div_mul_eq_div, eq_div_iff (mul_ne_zero four_ne_zero hk0)] at h2
  have h3 (r : ℕ) : Real.sin (r * m * π / k) ^ 2 = 1 / 2 - Real.cos (2 * r * m * π / k) / 2 := by
    rw [Real.sin_sq_eq_half_sub]
    ring_nf
  simp only [h3, mul_sub, sum_sub_distrib, mul_div_assoc', mul_one, ← sum_div]
  rw [h1, ← h2, Rat.cast_sub]
  ring

end Published3
