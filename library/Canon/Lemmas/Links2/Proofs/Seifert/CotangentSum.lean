import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Data.Int.Star
import Mathlib.Tactic

/-!
# A finite sum of cotangents

The sum over `0 < k < p` of `cot (k a π / p) cot (k π / p) sin² (k a n π / p)` occurs in the
spectral flow of a flat connection on a Brieskorn homology sphere. For coprime `a` and `p` and
`0 < n < p` its product with `2 / p` is computed modulo `4`.
-/

open Real Finset

namespace Published2.Links.Seifert

/-- The sum of the cosines of the multiples of an angle of order dividing `p`. -/
theorem sum_cos_mul {p : ℕ} (hp : 0 < p) (m : ℤ) :
    ∑ k ∈ Ico 1 p, cos (2 * π * k * m / p) = if (p : ℤ) ∣ m then (p : ℝ) - 1 else -1 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [sum_congr rfl fun (k : ℕ) _ => show cos (2 * π * k * ((p * c : ℤ) : ℝ) / p) = 1 by
      rw [← cos_int_mul_two_pi ((k : ℤ) * c)]
      congr 1
      push_cast
      field_simp]
    simp [Nat.cast_sub (Nat.succ_le_of_lt hp)]
  · have h1 : ∀ k : ℤ, 2 * π * m / p ≠ k * (2 * π) := fun k e => h ⟨k, by
      have e' : (m : ℝ) = p * k := by
        field_simp at e
        linarith
      exact_mod_cast e'⟩
    have h2 := sum_cos p h1 0
    rw [show (p : ℝ) * (2 * π * m / p) / 2 = m * π by field_simp, sin_int_mul_pi, zero_mul,
      zero_div, sum_range_eq_add_Ico _ hp] at h2
    have h3 : ∑ k ∈ Ico 1 p, cos (2 * π * k * m / p) =
        ∑ k ∈ Ico 1 p, cos (2 * π * m / p * k + 0) :=
      sum_congr rfl fun k _ => by congr 1; ring
    rw [h3]
    simp only [Nat.cast_zero, mul_zero, add_zero, cos_zero] at h2 ⊢
    linarith

/-- The sine of `k π / p` is not zero. -/
theorem sin_ne_zero {p k : ℕ} (hk : k ∈ Ico 1 p) : sin (k * π / p) ≠ 0 := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 hk
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1' : (0 : ℝ) < k := by exact_mod_cast h1
  have h2' : (k : ℝ) < p := by exact_mod_cast h2
  refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ hp, mul_comm π]
  exact mul_lt_mul_of_pos_right h2' pi_pos

/-- The finite Fourier sum of the cotangents. -/
noncomputable def sawtoothSum (p : ℕ) (m : ℤ) : ℝ :=
  ∑ k ∈ Ico 1 p, sin (2 * π * k * m / p) * cot (k * π / p)

theorem sawtoothSum_zero (p : ℕ) : sawtoothSum p 0 = 0 := by
  simp [sawtoothSum]

theorem sawtoothSum_succ (p : ℕ) (m : ℤ) :
    sawtoothSum p (m + 1) = sawtoothSum p m +
      (∑ k ∈ Ico 1 p, cos (2 * π * k * (m + 1 : ℤ) / p) +
        ∑ k ∈ Ico 1 p, cos (2 * π * k * m / p)) := by
  rw [sawtoothSum, sawtoothSum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hs := sin_ne_zero hk
  have e : (2 * π * k * (m + 1 : ℤ) / p : ℝ) = 2 * π * k * m / p + 2 * (k * π / p) := by
    push_cast
    ring
  rw [cot_eq_cos_div_sin, e]
  generalize 2 * π * k * m / p = A
  generalize k * π / p = φ at *
  rw [sin_add, cos_add, sin_two_mul, cos_two_mul]
  field_simp
  linear_combination 2 * sin A * cos φ * sin_sq_add_cos_sq φ

theorem sawtoothSum_add_mul {p : ℕ} (hp : 0 < p) (m c : ℤ) :
    sawtoothSum p (m + p * c) = sawtoothSum p m := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  refine sum_congr rfl fun k _ => ?_
  rw [show (2 * π * k * (m + p * c : ℤ) / p : ℝ) =
    2 * π * k * m / p + ((k * c : ℤ) : ℝ) * (2 * π) by push_cast; field_simp,
    sin_add_int_mul_two_pi]

theorem sawtoothSum_natCast {p m : ℕ} (h0 : 0 < m) (hm : m < p) :
    sawtoothSum p m = p - 2 * m := by
  have hp : 0 < p := h0.trans hm
  induction m, h0 using Nat.le_induction with
  | base =>
    have h := sawtoothSum_succ p 0
    rw [sum_cos_mul hp, sum_cos_mul hp, if_pos (dvd_zero _), sawtoothSum_zero,
      if_neg fun h => by have := Int.le_of_dvd one_pos (by simpa using h); omega] at h
    simp only [zero_add, Nat.cast_one] at h ⊢
    rw [h]
    ring
  | succ m h1 ih =>
    have h := sawtoothSum_succ p m
    rw [sum_cos_mul hp, sum_cos_mul hp,
      if_neg fun h => by have := Int.le_of_dvd (by omega) h; omega,
      if_neg fun h => by have := Int.le_of_dvd (by omega) h; omega, ih (by omega)] at h
    rw [Nat.cast_succ, h]
    push_cast
    ring

/-- **The sawtooth function** as a finite Fourier sum of cotangents. -/
theorem sawtoothSum_eq {p : ℕ} {m : ℤ} (hp : 0 < p) (hm : ¬ (p : ℤ) ∣ m) :
    sawtoothSum p m = p - 2 * m + 2 * p * (m / p : ℤ) := by
  have h0 := Int.emod_nonneg m (b := p) (by omega)
  have h1 := Int.emod_lt_of_pos m (b := p) (by omega)
  have h2 : m % p ≠ 0 := fun h => hm (Int.dvd_of_emod_eq_zero h)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
  have h3 := Int.emod_add_mul_ediv m p
  have h4 : sawtoothSum p m = p - 2 * r := by
    rw [← h3, sawtoothSum_add_mul hp, hr, sawtoothSum_natCast (by omega) (by omega)]
  have h5 : (r : ℝ) + p * (m / p : ℤ) = m := by
    rw [hr] at h3
    exact_mod_cast h3
  rw [h4, ← h5]
  ring

/-- The sum that occurs in the spectral flow. -/
noncomputable def cotSum (p : ℕ) (a n : ℤ) : ℝ :=
  ∑ k ∈ Ico 1 p, cot (k * a * π / p) * cot (k * π / p) * sin (k * (a * n) * π / p) ^ 2

theorem cotSum_succ {p : ℕ} {a : ℤ} (hp : 0 < p) (ha : IsCoprime a p) (n : ℤ) :
    2 * cotSum p a (n + 1) =
      2 * cotSum p a n + (sawtoothSum p (a * (n + 1)) + sawtoothSum p (a * n)) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [cotSum, cotSum, sawtoothSum, sawtoothSum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hs : sin (k * a * π / p) ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := sin_eq_zero_iff.1 h
    have hc' : (c * p : ℝ) = k * a := by
      field_simp at hc
      exact hc
    have hd : (p : ℤ) ∣ k * a := ⟨c, by rw [mul_comm (p : ℤ)]; exact_mod_cast hc'.symm⟩
    obtain ⟨h1, h2⟩ := mem_Ico.1 hk
    have := Int.le_of_dvd (by omega) (ha.symm.dvd_of_dvd_mul_right hd)
    omega
  have e1 : (k * (a * (n + 1 : ℤ)) * π / p : ℝ) = k * (a * n) * π / p + k * a * π / p := by
    push_cast
    ring
  have e2 : (2 * π * k * (a * (n + 1) : ℤ) / p : ℝ) =
      2 * (k * (a * n) * π / p) + 2 * (k * a * π / p) := by
    push_cast
    ring
  have e3 : (2 * π * k * (a * n : ℤ) / p : ℝ) = 2 * (k * (a * n) * π / p) := by
    push_cast
    ring
  rw [e1, e2, e3, cot_eq_cos_div_sin (k * a * π / p)]
  generalize cot (k * π / p) = C
  generalize k * (a * n) * π / p = A
  generalize k * a * π / p = φ at *
  rw [sin_add, sin_add, cos_two_mul, sin_two_mul, sin_two_mul, cos_two_mul]
  field_simp
  linear_combination C * cos φ * (sin A ^ 2 * sin_sq_add_cos_sq φ -
    sin φ ^ 2 * sin_sq_add_cos_sq A)

/-- **The sum modulo four.** For coprime `a` and `p` and `0 < n < p`. -/
theorem exists_cotSum_eq {p n : ℕ} {a : ℤ} (ha : IsCoprime a p) (h0 : 0 < n) (hn : n < p) :
    ∃ N : ℤ, 2 / p * cotSum p a n =
      2 * n - 1 - 2 * a * n ^ 2 / p + 2 * (a * n / p : ℤ) + 4 * N := by
  have hp : 0 < p := h0.trans hn
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd : ∀ m : ℕ, 0 < m → m < p → ¬ (p : ℤ) ∣ a * m := fun m h1 h2 h => by
    have := Int.le_of_dvd (by omega) (ha.symm.dvd_of_dvd_mul_left h)
    omega
  induction n, h0 using Nat.le_induction with
  | base =>
    have h := cotSum_succ hp ha 0
    have h1 : cotSum p a 0 = 0 := by simp [cotSum]
    have h2 := sawtoothSum_eq hp (hd 1 one_pos hn)
    rw [h1, mul_zero, mul_zero, sawtoothSum_zero, zero_add, zero_add, add_zero] at h
    rw [Nat.cast_one] at h2
    refine ⟨0, ?_⟩
    rw [Nat.succ_eq_add_one, zero_add, Nat.cast_one, Nat.cast_one, div_mul_eq_mul_div, h, h2]
    push_cast
    field_simp
    ring
  | succ n h1 ih =>
    obtain ⟨N, hN⟩ := ih (by omega)
    have h := cotSum_succ hp ha n
    have h2 := sawtoothSum_eq hp (hd n h1 (by omega))
    have h3 := sawtoothSum_eq hp (hd (n + 1) (by omega) hn)
    refine ⟨N + (a * n / p : ℤ), ?_⟩
    rw [Nat.cast_succ] at h3
    rw [div_mul_eq_mul_div] at hN
    rw [Nat.cast_succ, div_mul_eq_mul_div, h, add_div, hN, h2, h3]
    push_cast
    field_simp
    ring

end Published2.Links.Seifert
