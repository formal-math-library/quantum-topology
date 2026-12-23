/-
Habiro's sum for the Borromean rings, as a sum of ratios of sine products and of quantum factorials.
-/
import Canon.Lemmas.VolumeConjecture.BorromeanSum
import Canon.Published3.ColouredJones.BorromeanRings

/-!
# Habiro's sum for the Borromean rings

The summands of Habiro's formula at `exp (4πi/r)` are written by the proofs with products of sines
over the cancelled ranges, and officially with quantum factorials.  The two agree as long as no
factorial of a number below a colour vanishes; for odd `r` these are all the colours up to `r`.

## Main results

* `Published3.Links.BorromeanSum.sineFactorial_ne_zero`: the factorials for odd `r`.
* `Published3.Links.BorromeanSum.borromeanTerm_eq`: the summands.
* `Published3.Links.BorromeanSum.borromeanSum_eq`: the sums.
-/

open Finset Real

namespace Published3.Links.BorromeanSum

/-- A ratio of quantum factorials is a product of sines. -/
theorem sineFactorial_div {r a b : ℕ} (hab : a ≤ b) (h : sineFactorial r a ≠ 0) :
    sineFactorial r b / sineFactorial r a =
      2 ^ (b - a) * ∏ l ∈ Icc (a + 1) b, sin (l * (2 * π / r)) := by
  have e : sineFactorial r b = sineFactorial r a *
      ∏ l ∈ Icc (a + 1) b, 2 * sin (2 * π * l / r) := by
    have := prod_Ioc_consecutive (fun l : ℕ => 2 * sin (2 * π * l / r)) a.zero_le hab
    simpa only [sineFactorial, ← Finset.Icc_add_one_left_eq_Ioc, zero_add] using this.symm
  rw [e, mul_div_cancel_left₀ _ h, prod_mul_distrib, prod_const, Nat.card_Icc,
    Nat.add_sub_add_right]
  exact congrArg (_ * ·) (prod_congr rfl fun l _ => by rw [mul_div_assoc', mul_comm (l : ℝ)])

/-- With a quantum factorial those of the smaller numbers do not vanish. -/
theorem sineFactorial_ne_zero_of_le {r a b : ℕ} (hab : a ≤ b) (h : sineFactorial r b ≠ 0) :
    sineFactorial r a ≠ 0 := by
  rw [sineFactorial, prod_ne_zero_iff] at h ⊢
  exact fun l hl => h l (Icc_subset_Icc_right hab hl)

/-- For odd `r` the quantum factorials of the numbers below `r` do not vanish. -/
theorem sineFactorial_ne_zero {r m : ℕ} (hr : Odd r) (hm : m < r) : sineFactorial r m ≠ 0 := by
  rw [sineFactorial, prod_ne_zero_iff]
  intro l hl h
  obtain ⟨hl, hlm⟩ := mem_Icc.1 hl
  obtain ⟨z, hz⟩ := sin_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left two_ne_zero)
  have hr0 : (r : ℝ) ≠ 0 := by
    have := hr.pos
    positivity
  have e : z * r = 2 * l := by
    have h1 : π * (z * r - 2 * l) = 0 := by
      rw [eq_div_iff hr0] at hz
      linear_combination hz
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left pi_ne_zero)
  have hd : r ∣ 2 * l := by exact_mod_cast Dvd.intro_left z e
  exact absurd (Nat.le_of_dvd hl ((Nat.coprime_two_right.2 hr).dvd_of_dvd_mul_left hd)) (by omega)

variable {r : ℕ} {n : Fin 3 → ℕ} (hn : ∀ i, sineFactorial r (n i - 1) ≠ 0)

include hn

/-- **The summands** below all colours agree. -/
theorem borromeanTerm_eq {j : ℕ} (hj : ∀ i, j < n i) :
    VolumeConjecture.borromeanTerm r n j = borromeanTerm r (n 0) (n 1) (n 2) j := by
  have h (i : Fin 3) : sineFactorial r (n i + j) / sineFactorial r (n i - j - 1) =
      2 ^ (2 * j + 1) * ∏ l ∈ Icc (n i - j) (n i + j), sin (l * (2 * π / r)) := by
    have := hj i
    rw [sineFactorial_div (by omega) (sineFactorial_ne_zero_of_le (by omega) (hn i)),
      show n i + j - (n i - j - 1) = 2 * j + 1 by omega, show n i - j - 1 + 1 = n i - j by omega]
  have h' := sineFactorial_div (r := r) (show j ≤ 2 * j + 1 by omega)
    (sineFactorial_ne_zero_of_le (by have := hj 0; omega) (hn 0))
  have h1 : sineFactorial r 1 = 2 * sin (2 * π / r) := by simp [sineFactorial]
  have e : (2 : ℝ)⁻¹ * (2 ^ (2 * j + 1) * 2 ^ (2 * j + 1) * 2 ^ (2 * j + 1)) *
      ((2 ^ (j + 1)) ^ 2)⁻¹ = 16 ^ j := by
    have h16 : (16 : ℝ) ^ j = (2 ^ j) ^ 4 := by rw [pow_right_comm]; norm_num
    rw [h16, ← div_eq_mul_inv, div_eq_iff (by positivity)]
    ring
  rw [borromeanTerm, ← div_mul_div_comm, ← div_mul_div_comm, h, h, h,
    ← inv_div (sineFactorial r (2 * j + 1)), h', h1, VolumeConjecture.borromeanTerm,
    Fin.prod_univ_three, show 2 * j + 1 - j = j + 1 by omega, show (-16 : ℝ) = -1 * 16 by norm_num,
    mul_pow, ← e]
  simp only [div_eq_mul_inv, mul_inv, inv_pow, mul_pow]
  ring

/-- **The sums** agree. -/
theorem borromeanSum_eq :
    VolumeConjecture.borromeanSum r n = borromeanSum r (n 0) (n 1) (n 2) := by
  rw [VolumeConjecture.borromeanSum_eq_sum_range (N := min (n 0) (min (n 1) (n 2))) ?_]
  · refine sum_congr rfl fun j hj => borromeanTerm_eq hn ?_
    have := mem_range.1 hj
    intro i
    fin_cases i <;> simp <;> omega
  · rcases min_choice (n 0) (min (n 1) (n 2)) with h | h
    · exact ⟨0, h.ge⟩
    · rcases min_choice (n 1) (n 2) with h' | h'
      · exact ⟨1, (h.trans h').ge⟩
      · exact ⟨2, (h.trans h').ge⟩

end Published3.Links.BorromeanSum
