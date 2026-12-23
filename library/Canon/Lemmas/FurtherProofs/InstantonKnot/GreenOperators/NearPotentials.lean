/-
Potentials on the strip near one with an invertible operator.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks

/-!
# Nearby potentials on the strip

Operators on the strip are invertible with one bound for all potentials near a given one.

## Main result

* `FurtherProofs.InstantonKnot.exists_forall_clockOperator`
-/

open ContinuousLinearMap FloerAnalysis Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Potentials near one with an invertible operator** have invertible operators, too, and no clock
is needed. The bound is the same for all of them. -/
theorem exists_forall_clockOperator {d : ℕ}
    {R : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths (IntervalFunctions d 0 1)}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (h : (greenOperator R (pageStripTerm 0 1 Q)).IsInvertible) :
    ∃ A : ℝ, ∃ ε > 0, ∀ S, ‖S - Q‖ ≤ ε → ‖S‖ ≤ A ∧
      ∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ A ∧
        let T := clockOperator R (pageStripTerm 0 1 S) w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ A * ‖T x‖ := by
  set T₀ := greenOperator R (pageStripTerm 0 1 Q) with hT₀
  have h1 (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
      ‖greenOperator R (pageStripTerm 0 1 S) - T₀‖ ≤ ‖S - Q‖ * ‖R‖ := by
    rw [hT₀, greenOperator_sub]
    refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg R))
    refine opNorm_le_bound _ (norm_nonneg (S - Q)) (norm_fibreMul_le fun t => ?_)
    refine opNorm_le_bound _ (norm_nonneg (S - Q)) fun x => ?_
    have h2 : (pageStripTerm 0 1 S - pageStripTerm 0 1 Q) t x =
        changeInterval 0 1 0 1 (sliceTerm 0 1 (S - Q) t (changeInterval 0 1 0 1 x)) := by
      have h3 : sliceTerm 0 1 (S - Q) t = (sliceTerm 0 1 S t - sliceTerm 0 1 Q t :
          IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1) := by
        rw [sliceTerm_apply, sliceTerm_apply, sliceTerm_apply, ← map_sub]
        rfl
      change pageStripTerm 0 1 S t x - pageStripTerm 0 1 Q t x = _
      simp only [h3, pageStripTerm_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    have h3 (y : IntervalFunctions d 0 1) :
        ‖(changeInterval 0 1 0 1 y : IntervalFunctions d 0 1)‖ ≤ ‖y‖ := by
      simpa using (changeInterval (d := d) 0 1 0 1).le_of_opNorm_le norm_changeInterval_le y
    have h4 : ‖(sliceTerm 0 1 (S - Q) t : IntervalFunctions d 0 1 →L[ℝ] _)‖ ≤ ‖S - Q‖ :=
      norm_fibreMul_restrict_le (norm_nonneg (S - Q)) fun s _ => (S - Q).norm_coe_le_norm (s, t)
    rw [h2]
    exact (h3 _).trans (le_of_opNorm_le_of_le _ h4 (h3 x))
  have h2 : ∀ᶠ T in 𝓝 T₀, T.IsInvertible ∧ ‖T.inverse‖ < ‖T₀.inverse‖ + 1 := by
    have h3 := h.contDiffAt_map_inverse (n := 0).continuousAt
    obtain ⟨e, he⟩ := h
    exact (he ▸ e.nhds : ∀ᶠ T in 𝓝 T₀, T.IsInvertible).and
      (h3.norm.eventually_lt_const (lt_add_one _))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨max (‖Q‖ + 1) (‖T₀.inverse‖ + 1), min 1 (δ / (2 * (‖R‖ + 1))), by positivity,
    fun S hS => ?_⟩
  obtain ⟨hS1, hS2⟩ := le_min_iff.1 hS
  rw [le_div_iff₀ (by positivity)] at hS2
  obtain ⟨h3, h4⟩ := h2 (greenOperator R (pageStripTerm 0 1 S)) (by
    rw [mem_ball_iff_norm]
    have := norm_nonneg (S - Q)
    linarith [h1 S])
  refine ⟨?_, 0, zero_le_one, 0, ?_, ?_, fun x => ?_⟩
  · exact (norm_le_norm_add_norm_sub' S Q).trans (le_max_of_le_left (by linarith))
  · rw [norm_zero]
    positivity
  · exact (isInvertible_equiv_comp (e := .prodUnique ℝ (SquarePaths _) (Fin 0 → ℝ))).1 h3
  · have h5 := (greenOperator R (pageStripTerm 0 1 S)).inverse.le_of_opNorm_le h4.le
      (greenOperator R (pageStripTerm 0 1 S) x)
    rw [h3.inverse_apply_self] at h5
    exact h5.trans (mul_le_mul (le_max_right _ _) (norm_fst_le (clockOperator R _ _ x))
      (norm_nonneg _) (by positivity))

end FurtherProofs.InstantonKnot
