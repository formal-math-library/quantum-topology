/-
The possible rates of necks around surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Sums
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RateSet

/-!
# Rates of necks of higher genus

A neck around a surface of genus `k + 1` behaves like `k` necks of genus two.  So its rates are the
sums of `k` rates of such necks.

## Main definitions

* `FurtherProofs.PropertyP.rateSums R c`: the possible rates for surfaces of Euler characteristic
  `-c`.
* `FurtherProofs.PropertyP.topRate R`: the largest absolute value for surfaces of genus two.

## Main results

* `FurtherProofs.PropertyP.norm_le_of_mem_rateSums`
-/

open Finset

noncomputable section

namespace FurtherProofs.PropertyP

/-- The possible rates of a neck around a surface of Euler characteristic `-c`: sums of `c / 2`
rates of necks of genus two. -/
def rateSums (R : ℚ) (c : ℤ) : Finset ℂ :=
  if c < 0 then ∅ else sumsOf (rateSet R) (c / 2).toNat

/-- The largest absolute value of a rate of a neck of genus two. -/
def topRate (R : ℚ) : ℝ := (|R| : ℝ) ^ (1 / 4 : ℝ)

variable {R : ℚ}

theorem rateSums_two_mul (k : ℕ) : rateSums R (2 * k) = sumsOf (rateSet R) k := by
  rw [rateSums, if_neg (by lia), show ((2 * k : ℤ) / 2).toNat = k by simp]

theorem mem_rateSums {k : ℕ} {r : ℂ} :
    r ∈ rateSums R (2 * k) ↔ ∃ s : Fin k → ℂ, (∀ i, s i ∈ rateSet R) ∧ ∑ i, s i = r := by
  rw [rateSums_two_mul, sumsOf]
  simp

theorem topRate_pos (hR : R ≠ 0) : 0 < topRate R :=
  Real.rpow_pos_of_pos (by simpa using hR) _

theorem norm_le_topRate {r : ℂ} (h : r ∈ rateSet R) : ‖r‖ ≤ topRate R := by
  rcases mem_rateSet.1 h with rfl | h
  · rw [norm_zero]
    exact Real.rpow_nonneg (abs_nonneg _) _
  · have h1 : ‖r‖ ^ 8 = (|R| : ℝ) ^ 2 := by
      rw [← norm_pow, h, norm_pow, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    have h2 : topRate R ^ 8 = (|R| : ℝ) ^ 2 := by
      rw [topRate, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast]
      norm_num
    exact ((pow_left_inj₀ (norm_nonneg r) (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)).1
      (h1.trans h2.symm)).le

/-- **The rates for surfaces of Euler characteristic `-c`** are at most `topRate R * c / 2`. -/
theorem norm_le_of_mem_rateSums {c : ℤ} {r : ℂ} (h : r ∈ rateSums R c) :
    ‖r‖ ≤ topRate R * c / 2 := by
  rw [rateSums] at h
  split_ifs at h with hc
  · simp at h
  obtain ⟨s, hs, rfl⟩ := mem_image.1 h
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    norm_le_topRate (Fintype.mem_piFinset.1 hs i)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  have h1 : ((c / 2).toNat : ℤ) * 2 ≤ c := by omega
  have h2 : ((c / 2).toNat : ℝ) * 2 ≤ c := by exact_mod_cast h1
  linarith

end FurtherProofs.PropertyP
