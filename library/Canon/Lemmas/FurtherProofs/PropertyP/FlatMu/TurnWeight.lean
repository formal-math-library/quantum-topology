/-
The solutions of a linear equation on the line which decay on both ends.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFamily

/-!
# Solutions which decay on both ends

Let `ρ` fall from `1` to `-1`.  For `κ > 0` the solutions of the equation `E' = κ ρ E` decay
exponentially on both ends of the line.

## Main results

* `FurtherProofs.PropertyP.IsTurn.exists_hasDerivAt`: the solution.
-/

open Set MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {ρ : ℝ → ℝ} {κ : ℝ}

/-- The function of the time, backwards. -/
theorem IsTurn.neg (hρ : IsTurn ρ) : IsTurn fun t => -ρ (-t) where
  contDiff := (hρ.contDiff.comp contDiff_neg).neg
  antitone := fun _ _ h => neg_le_neg (hρ.antitone (neg_le_neg h))
  eq_one h := by rw [hρ.eq_neg_one (by linarith), neg_neg]
  eq_zero h := by rw [hρ.eq_zero (by rwa [abs_neg]), neg_zero]
  eq_neg_one h := by rw [hρ.eq_one (by linarith)]

private theorem IsTurn.integral_le_aux (hρ : IsTurn ρ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ρ s ≤ 5 - t := by
  have h0 : ∀ b, 0 ≤ b → ∫ s in (0 : ℝ)..b, ρ s ≤ 0 := fun b hb => by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hb fun s hs => neg_nonneg.2
      ((hρ.antitone hs.1).trans_eq (hρ.eq_zero (by norm_num)))
  rcases le_total t 5 with h1 | h1
  · exact (h0 t ht).trans (by linarith)
  · have hi := fun a b => hρ.contDiff.continuous.intervalIntegrable (μ := volume) a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 5) (hi 5 t),
      intervalIntegral.integral_congr (g := fun _ => (-1 : ℝ)) (a := 5) fun s hs => by
        rw [uIcc_of_le h1] at hs
        exact hρ.eq_neg_one hs.1, intervalIntegral.integral_const, smul_eq_mul]
    linarith [h0 5 (by norm_num)]

theorem IsTurn.integral_le (hρ : IsTurn ρ) (t : ℝ) : ∫ s in (0 : ℝ)..t, ρ s ≤ 5 - |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hρ.integral_le_aux ht
  · have h := hρ.neg.integral_le_aux (neg_nonneg.2 ht)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg, neg_zero,
      ← intervalIntegral.integral_symm] at h
    rwa [abs_of_nonpos ht]

/-- **The solution of the equation** `E' = κ ρ E` decays on both ends. -/
theorem IsTurn.exists_hasDerivAt (hρ : IsTurn ρ) (hκ : 0 < κ) :
    ∃ E : ℝ → ℝ, (∀ t, HasDerivAt E (κ * ρ t * E t) t) ∧ (∀ t, E t ≠ 0) ∧ MemLp E 2 volume := by
  have h1 : ∀ t, HasDerivAt (fun t => Real.exp (κ * ∫ s in (0 : ℝ)..t, ρ s))
      (κ * ρ t * Real.exp (κ * ∫ s in (0 : ℝ)..t, ρ s)) t := fun t =>
    ((hρ.contDiff.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul
      κ).exp.congr_deriv (mul_comm _ _)
  have h2 : Continuous fun t => Real.exp (κ * ∫ s in (0 : ℝ)..t, ρ s) :=
    continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  refine ⟨_, h1, fun t => (Real.exp_pos _).ne', (memLp_two_iff_integrable_sq
    h2.aestronglyMeasurable).2 ?_⟩
  refine ((FloerAnalysis.integrable_exp_neg_const_mul_abs (δ := 2 * κ) (by positivity)).const_mul
    (Real.exp (10 * κ))).mono' (h2.pow 2).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (hρ.integral_le t) hκ.le]

end FurtherProofs.PropertyP
