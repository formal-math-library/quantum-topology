import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Functions of one variable with a critical point of order three

Where the first two derivatives of a smooth function of one variable vanish and the third one does
not, the function is a constant plus the cube of a smooth coordinate.
-/

open Set Topology
open scoped ContDiff

namespace Published2.Morse

/-- The `k`-th derivative at the origin of a constant plus `t ^ k * h t`. -/
theorem iteratedDeriv_const_add_pow_mul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {k : ℕ} (hk : 0 < k)
    (c : ℝ) : iteratedDeriv k (fun t => c + t ^ k * h t) 0 = k.factorial * h 0 := by
  have h1 : ContDiffAt ℝ k (fun t : ℝ => t ^ k) 0 := (contDiff_id.pow k).contDiffAt
  have h2 : ContDiffAt ℝ k h 0 := (hh.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [iteratedDeriv_const_add hk, iteratedDeriv_fun_mul h1 h2, Finset.sum_eq_single k]
  · rw [iteratedDeriv_fun_pow_zero]
    simp
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · simp

/-- Hadamard's lemma in one variable. -/
theorem exists_eq_add_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ t, g t = g 0 + t * h t := by
  refine ⟨fun t => Hadamard.meanFDeriv g t 1,
    (Hadamard.contDiff_meanFDeriv hg).clm_apply contDiff_const, fun t => ?_⟩
  have h1 := Hadamard.meanFDeriv_apply hg t
  have h2 : Hadamard.meanFDeriv g t t = t * Hadamard.meanFDeriv g t 1 := by
    simpa using (Hadamard.meanFDeriv g t).map_smul t 1
  linarith

/-- A function whose first two derivatives vanish at the origin is a constant plus a multiple of the
cube. -/
theorem exists_eq_add_cube_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h1 : deriv g 0 = 0)
    (h2 : iteratedDeriv 2 g 0 = 0) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, g t = g 0 + t ^ 3 * h t) ∧
      iteratedDeriv 3 g 0 = 6 * h 0 := by
  obtain ⟨a, ha, hga⟩ := exists_eq_add_mul hg
  obtain ⟨b, hb, hab⟩ := exists_eq_add_mul ha
  obtain ⟨c, hc, hbc⟩ := exists_eq_add_mul hb
  have h3 : a 0 = 0 := by
    have := iteratedDeriv_const_add_pow_mul ha one_pos (g 0)
    simp only [pow_one, ← hga, iteratedDeriv_one, h1] at this
    simpa using this.symm
  have h4 (t : ℝ) : g t = g 0 + t ^ 2 * b t := by rw [hga, hab, h3]; ring
  have h5 : b 0 = 0 := by
    have := iteratedDeriv_const_add_pow_mul hb two_pos (g 0)
    simp only [← h4, h2] at this
    simpa using this.symm
  have h6 (t : ℝ) : g t = g 0 + t ^ 3 * c t := by rw [h4, hbc, h5]; ring
  refine ⟨c, hc, h6, ?_⟩
  have := iteratedDeriv_const_add_pow_mul hc three_pos (g 0)
  simp only [← h6] at this
  simpa [Nat.factorial] using this

/-- **A critical point of order three.**  If the first two derivatives of the smooth function `g`
vanish at the origin and the third one does not, then `g` is there a constant plus the cube of a
smooth coordinate. -/
theorem exists_cube_coordinate {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h1 : deriv g 0 = 0)
    (h2 : iteratedDeriv 2 g 0 = 0) (h3 : iteratedDeriv 3 g 0 ≠ 0) :
    ∃ (U : Set ℝ) (τ : ℝ → ℝ) (c : ℝ), IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ τ 0 = 0 ∧ c ≠ 0 ∧
      HasDerivAt τ c 0 ∧ ∀ t ∈ U, g t = g 0 + τ t ^ 3 := by
  obtain ⟨h, hh, hgh, h4⟩ := exists_eq_add_cube_mul hg h1 h2
  have h5 : h 0 ≠ 0 := fun h0 => h3 (by rw [h4, h0, mul_zero])
  -- a smooth cube root of `h`
  obtain ⟨U, ρ, hU, h0U, hρ, hρh⟩ : ∃ (U : Set ℝ) (ρ : ℝ → ℝ), IsOpen U ∧ 0 ∈ U ∧
      ContDiffOn ℝ ∞ ρ U ∧ ∀ t ∈ U, ρ t ^ 3 = h t := by
    obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * h 0 := by
      rcases h5.lt_or_gt with h6 | h6
      · exact ⟨-1, by norm_num, by linarith⟩
      · exact ⟨1, by norm_num, by linarith⟩
    refine ⟨{t | 0 < σ * h t}, fun t => σ * (σ * h t) ^ (3⁻¹ : ℝ),
      isOpen_lt continuous_const (continuous_const.mul hh.continuous), hσ0,
      contDiffOn_const.mul ((contDiff_const.mul hh).contDiffOn.rpow_const_of_ne fun t ht =>
        (ht : 0 < σ * h t).ne'), fun t ht => ?_⟩
    have h6 : ((σ * h t) ^ (3⁻¹ : ℝ)) ^ 3 = σ * h t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
      norm_num
    rw [mul_pow, h6]
    linear_combination (σ ^ 2 + 1) * h t * hσ
  have h6 := ((hρ.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasDerivAt
  refine ⟨U, fun t => t * ρ t, ρ 0, hU, h0U, contDiffOn_id.mul hρ, zero_mul _, fun h7 => ?_, ?_,
    fun t ht => ?_⟩
  · exact h5 (by rw [← hρh 0 h0U, h7]; simp)
  · simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul h6
  · rw [hgh, mul_pow, hρh t ht]

end Published2.Morse
