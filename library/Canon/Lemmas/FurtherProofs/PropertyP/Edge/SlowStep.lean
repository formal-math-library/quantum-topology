/-
Smooth steps whose slope times the distance from their end is small.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Slow steps

A smooth function can rise from `0` to `1` on a short interval below `0` so that its slope is at
most a small multiple of the inverse distance from `0`: it is a step in the logarithm of the
distance.

## Main results

* `FurtherProofs.PropertyP.exists_slowStep`
-/

open Set Filter Topology
open scoped ContDiff

namespace FurtherProofs.PropertyP

/-- **Slow steps.** There is a smooth step from `0` left of `-η` to `1` near `0` whose slope at `t`
is at most `ε / |t|`. -/
theorem exists_slowStep {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ -η, χ t = 0) ∧
      (∃ δ > 0, ∀ t, -δ ≤ t → χ t = 1) ∧ ∀ t ≤ 0, 0 ≤ deriv χ t ∧ -t * deriv χ t ≤ ε := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, deriv Real.smoothTransition x ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hσ.continuous_deriv (by simp)).continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rcases not_and_or.1 hx with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds (not_le.1 h)] with y hy
          using Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq, deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds (not_le.1 h)] with y hy
          using Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq, deriv_const]
  set a : ℝ := ε / (|C| + 1)
  have ha : 0 < a := by positivity
  have haC : ∀ x, a * deriv Real.smoothTransition x ≤ ε := fun x => by
    have h1 : deriv Real.smoothTransition x ≤ |C| + 1 := by linarith [hC x, le_abs_self C]
    calc a * deriv Real.smoothTransition x ≤ a * (|C| + 1) := by gcongr
      _ = ε := div_mul_cancel₀ _ (by positivity)
  set g : ℝ → ℝ := fun t => Real.smoothTransition (a * (Real.log η - Real.log t))
  set δ : ℝ := η * Real.exp (-a⁻¹)
  have hδ : 0 < δ := by positivity
  have hg1 : ∀ t, -δ ≤ t → t < 0 → g t = 1 := fun t h1 h2 => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h3 : Real.log t ≤ Real.log η - a⁻¹ := by
      rw [← Real.log_neg_eq_log, sub_eq_add_neg, ← Real.log_exp (-a⁻¹),
        ← Real.log_mul hη.ne' (Real.exp_ne_zero _)]
      exact Real.log_le_log (by linarith) (by linarith)
    calc (1 : ℝ) = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
      _ ≤ a * (Real.log η - Real.log t) := by gcongr; linarith
  set χ : ℝ → ℝ := fun t => if t < 0 then g t else 1
  have hχg : ∀ t < 0, χ =ᶠ[𝓝 t] g := fun t ht => by
    filter_upwards [eventually_lt_nhds ht] with y hy using if_pos hy
  have hχ1 : ∀ t, -δ ≤ t → χ t = 1 := fun t ht => by
    by_cases h : t < 0
    · exact (if_pos h).trans (hg1 t ht h)
    · exact if_neg h
  have hdg : ∀ t < 0, HasDerivAt g
      (deriv Real.smoothTransition (a * (Real.log η - Real.log t)) * (a * -t⁻¹)) t := fun t ht =>
    ((hσ.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
      (((Real.hasDerivAt_log ht.ne).const_sub (Real.log η)).const_mul a)
  refine ⟨χ, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t ht => ?_,
    ⟨δ, hδ, hχ1⟩, fun t ht => ?_⟩
  · by_cases ht : t < 0
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hχg t ht)
      refine hσ.contDiffAt.comp t (contDiffAt_const.mul (contDiffAt_const.sub ?_))
      exact Real.contDiffAt_log.2 ht.ne
    · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (1 : ℝ))) ?_
      filter_upwards [eventually_gt_nhds (show -δ < t by linarith [not_lt.1 ht])] with y hy
        using hχ1 y hy.le
  · by_cases h : t < 0
    · rw [show χ t = g t from if_pos h]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [show χ t = 1 from if_neg h]
      exact ⟨zero_le_one, le_rfl⟩
  · rw [show χ t = g t from if_pos (by linarith)]
    refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le ?_)
    rw [← Real.log_neg_eq_log t]
    exact sub_nonpos.2 (Real.log_le_log hη (by linarith))
  · rcases ht.lt_or_eq with h | rfl
    · have h0 : 0 ≤ deriv Real.smoothTransition (a * (Real.log η - Real.log t)) :=
        Real.smoothTransition.monotone.deriv_nonneg
      rw [(hχg t h).deriv_eq, (hdg t h).deriv]
      constructor
      · have : 0 ≤ -t⁻¹ := by
          rw [neg_nonneg]
          exact (inv_lt_zero.2 h).le
        positivity
      · refine le_trans (le_of_eq ?_) (haC (a * (Real.log η - Real.log t)))
        linear_combination (a * deriv Real.smoothTransition (a * (Real.log η - Real.log t))) *
          mul_inv_cancel₀ h.ne
    · have he : χ =ᶠ[𝓝 0] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds (show -δ < (0 : ℝ) by linarith)] with y hy
          using hχ1 y hy.le
      rw [he.deriv_eq, deriv_const]
      simp [hε.le]

end FurtherProofs.PropertyP
