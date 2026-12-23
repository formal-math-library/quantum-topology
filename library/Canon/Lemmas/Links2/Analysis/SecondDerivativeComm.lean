import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The second derivative of an arbitrary function

Where a derivative does not exist it counts as zero.  With this convention the second derivative of
every real function on a normed space is symmetric, without a condition on the function.

## Main results

* `Published2.Links.Analysis.fderiv_fderiv_comm`: the symmetry.
-/

open Filter Topology Set

namespace Published2.Links.Analysis

/-- **The second derivative of any function is symmetric.**  If it is not zero at `x`, then near `x`
the first derivative does not vanish in some cone with the vertex `x`, and so the function is
differentiable in this cone. -/
theorem fderiv_fderiv_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → ℝ)
    (x v w : V) : fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ f) x
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  set B := fderiv ℝ (fderiv ℝ f) x
  have hx : HasFDerivAt (fderiv ℝ f) B x := hd.hasFDerivAt
  by_contra hne
  obtain ⟨a, b, hab⟩ : ∃ a b, 0 < B a b := by
    by_contra! h
    have h0 (a b : V) : B a b = 0 := (h a b).antisymm (by simpa using h (-a) b)
    exact hne (by rw [h0, h0])
  have ha : 0 < ‖a‖ := norm_pos_iff.2 fun h => by simp [h] at hab
  have hb : 0 < ‖b‖ := norm_pos_iff.2 fun h => by simp [h] at hab
  obtain ⟨c, hc, hca⟩ : ∃ c, 0 < c ∧ c * ‖a‖ < B a b :=
    ⟨B a b / (2 * ‖a‖), by positivity, by field_simp; linarith⟩
  -- in a cone at `x` the function is differentiable
  have hr : ∀ᶠ y in 𝓝 x, c * ‖y - x‖ ≤ B (y - x) b → y ≠ x → DifferentiableAt ℝ f y := by
    rcases eq_or_ne (fderiv ℝ f x) 0 with h0 | h0
    · filter_upwards [hx.isLittleO.def (c := c / (2 * ‖b‖)) (by positivity)] with y hy h1 h2
      by_contra h3
      rw [fderiv_zero_of_not_differentiableAt h3, h0, sub_zero, zero_sub, norm_neg] at hy
      have h4 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
      have h5 := (h1.trans (le_abs_self _)).trans ((B (y - x)).le_of_opNorm_le hy b)
      have h6 : c / (2 * ‖b‖) * ‖y - x‖ * ‖b‖ = c * ‖y - x‖ / 2 := by field_simp
      have := mul_pos hc h4
      linarith
    · filter_upwards [hx.continuousAt.eventually_ne h0] with y hy _ _
      by_contra h3
      exact hy (fderiv_zero_of_not_differentiableAt h3)
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.1 hr
  set s : Set V := {y | c * ‖y - x‖ ≤ B (y - x) b} ∩ Metric.ball x r with hs
  have hxs : x ∈ s := ⟨by simp, Metric.mem_ball_self hr0⟩
  have ho : IsOpen ({y | c * ‖y - x‖ < B (y - x) b} ∩ Metric.ball x r) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).inter Metric.isOpen_ball
  have hline : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
    have h : Continuous fun t : ℝ => x + t • a := by fun_prop
    simpa using h.tendsto 0
  refine hne (Convex.second_derivative_within_at_symmetric (s := s) (f := f) ?_ ?_ (fun y hy => ?_)
    hxs hx.hasFDerivWithinAt v w)
  · refine Convex.inter (fun y hy z hz p q hp hq hpq => ?_) (convex_ball x r)
    have h1 : p • y + q • z - x = p • (y - x) + q • (z - x) := by
      linear_combination (norm := module) hpq • x
    have h2 := norm_add_le (p • (y - x)) (q • (z - x))
    rw [norm_smul_of_nonneg hp, norm_smul_of_nonneg hq] at h2
    have h3 := mul_le_mul_of_nonneg_left hy hp
    have h4 := mul_le_mul_of_nonneg_left hz hq
    have h5 := mul_le_mul_of_nonneg_left h2 hc.le
    simp only [mem_ofPred_eq, h1, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h3 h4 ⊢
    linarith
  · obtain ⟨t, ht, ht0⟩ := ((hline.mono_left nhdsWithin_le_nhds).eventually
      (Metric.ball_mem_nhds x hr0) |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨x + t • a, interior_maximal ?_ ho ⟨?_, ht⟩⟩
    · exact inter_subset_inter_left _ fun y hy => by
        rw [mem_ofPred_eq] at hy ⊢
        exact hy.le
    · have h1 := mul_lt_mul_of_pos_left hca ht0
      simp only [mem_ofPred_eq, add_sub_cancel_left, norm_smul_of_nonneg (le_of_lt ht0), map_smul,
        smul_apply, smul_eq_mul]
      linarith
  · have hy' := interior_subset hy
    refine (hr y hy'.2 hy'.1 ?_).hasFDerivAt
    rintro rfl
    obtain ⟨t, ht, ht0⟩ := ((hline.mono_left nhdsWithin_le_nhds).eventually
      (mem_interior_iff_mem_nhds.1 hy) |>.and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have h1 := ht.1
    simp only [mem_ofPred_eq, add_sub_cancel_left, map_smul, smul_apply, smul_eq_mul] at h1
    have h2 := mul_neg_of_neg_of_pos ht0 hab
    have h3 := mul_nonneg hc.le (norm_nonneg (t • a))
    linarith

end Published2.Links.Analysis
