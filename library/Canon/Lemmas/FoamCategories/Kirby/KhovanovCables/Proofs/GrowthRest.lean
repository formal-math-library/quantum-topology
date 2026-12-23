/-
Where a growing finger is at rest.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowthFunction

/-!
# Where a growing finger is at rest

A growing finger moves near its end only, and it is empty beyond.

## Main results

* `FoamCat.KirbyColour.growth_neg`: beyond its end the finger is empty.
* `FoamCat.KirbyColour.growth_eq_of_forall`: away from the places of its end it is at rest.
-/

open Set
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

theorem windowBump_eq_zero_of_forall {δ x : ℝ} (hδ : 0 < δ)
    (hx : ∀ k : ℤ, δ ≤ |x - k * (2 * Real.pi)|) : windowBump δ x = 0 := by
  by_contra h
  obtain ⟨k, hk⟩ := exists_int_abs_lt hδ (not_le.1 fun hc => h (windowBump_eq_zero_iff.2 hc))
  exact (hx k).not_gt hk

variable {ε r δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 6)
include hδ hδ'

/-- **Beyond its end the finger is empty.** -/
theorem growth_neg (hε : 0 < ε) (hr : 0 < r) (hδr : 2 * (ε * r) ^ 2 ≤ δ ^ 2) {t x : ℝ}
    (hx : ∀ k : ℤ, fingerEnd δ t + δ < |x - k * (2 * Real.pi)|) : growth ε r δ (t, x) < 0 := by
  have hend := fingerEnd_mem hδ hδ' t
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hw : turningWave δ (fingerEnd δ t, x) = -1 := by
    have h1 : turnShare δ x = turnShare δ (x - fingerEnd δ t) := by
      refine turnShare_eq_of_forall fun u hu => windowBump_eq_zero_of_forall hδ fun k => ?_
      rw [uIcc_of_ge (by linarith [hend.1])] at hu
      have h2 := abs_sub_abs_le_abs_sub (x - k * (2 * Real.pi)) (x - u)
      rw [show x - k * (2 * Real.pi) - (x - u) = u - k * (2 * Real.pi) by ring,
        abs_of_nonneg (sub_nonneg.2 hu.2)] at h2
      linarith [hx k, hu.1]
    simp only [turningWave, h1]
    ring
  obtain ⟨k, hk⟩ := exists_int_abs_le_pi (x - 2 * δ)
  have h1 : 3 * δ ≤ |x - 2 * δ - k * (2 * Real.pi)| := by
    have h2 := abs_sub_abs_le_abs_sub (x - k * (2 * Real.pi)) (2 * δ)
    rw [sub_right_comm, abs_of_pos (by linarith : 0 < 2 * δ)] at h2
    linarith [hx k, hend.1]
  have h2 := le_angleSquare (by linarith) (by linarith) h1 hk
  rw [periodic_angleSquare.sub_int_mul_eq k] at h2
  have h3 : 2 * r ^ 2 ≤ angleSquare (x - 2 * δ) / ε ^ 2 := by
    rw [le_div_iff₀ (pow_pos hε 2)]
    nlinarith
  have h4 : r ^ 2 * (2 * restProfile (3 * t) - 1) ≤ r ^ 2 :=
    mul_le_of_le_one_right hr2.le (by linarith [(restProfile_mem_Icc (3 * t)).2])
  have h5 := restProfile_mem_Icc (3 * t - 1)
  simp only [growth, hw]
  nlinarith [mul_nonneg (sub_nonneg.2 h5.2) (show 0 ≤ -r ^ 2 -
    (r ^ 2 * (2 * restProfile (3 * t) - 1) - angleSquare (x - 2 * δ) / ε ^ 2) by linarith)]

/-- **Away from the places of its end the finger is at rest.** -/
theorem growth_eq_of_forall {s t x η : ℝ} (hs : 7 / 8 ≤ 3 * s - 1) (hst : s ≤ t)
    (hη : fingerEnd δ t - fingerEnd δ s + δ ≤ η)
    (hx : ∀ k : ℤ, η < |x - fingerEnd δ s - k * (2 * Real.pi)|) :
    growth ε r δ (t, x) = growth ε r δ (s, x) := by
  have hm : fingerEnd δ s ≤ fingerEnd δ t := add_le_add_right (mul_le_mul_of_nonneg_left
    (monotone_restProfile (by linarith)) (by linarith [Real.pi_gt_three])) _
  rw [growth_of_ge hs, growth_of_ge (by linarith)]
  congr 1
  refine turningWave_eq_of_forall fun c hc => windowBump_eq_zero_of_forall hδ fun k => ?_
  rw [uIcc_of_ge hm] at hc
  have h2 := abs_sub_abs_le_abs_sub (x - fingerEnd δ s - k * (2 * Real.pi)) (c - fingerEnd δ s)
  rw [show x - fingerEnd δ s - k * (2 * Real.pi) - (c - fingerEnd δ s) =
    x - c - k * (2 * Real.pi) by ring, abs_of_nonneg (sub_nonneg.2 hc.1)] at h2
  linarith [hx k, hc.2]

end FoamCat.KirbyColour

end
