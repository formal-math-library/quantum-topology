/-
The flow of a field that depends on time, near a common zero.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral

/-!
# Flows near a common zero

A smooth vector field that depends on time and vanishes at the origin at all times has a smooth flow
over the unit interval near the origin.

## Main definition and result

* `LaszloCone.IsSolution`: solutions over the unit interval that stay in a ball.
* `LaszloCone.exists_timeFlow`: the flow.
-/

open Filter Topology Metric Set
open scoped ContDiff

noncomputable section

namespace LaszloCone

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The curve `c` solves the equation `c' = Q (t, c)` over the unit interval and stays in the ball
of radius `r`. -/
def IsSolution (Q : ℝ × W → W) (r : ℝ) (c : ℝ → W) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball (0 : W) r ∧ HasDerivAt c (Q (t, c t)) t

/-- **The flow near a common zero** of a field that depends on time. -/
theorem exists_timeFlow [FiniteDimensional ℝ W] {Q : ℝ × W → W} {r : ℝ} (hr : 0 < r)
    (hQ : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ w ∈ ball (0 : W) r, ContDiffAt ℝ ∞ Q (t, w))
    (h0 : ∀ t, Q (t, 0) = 0) :
    ∃ β : ℝ → W → W, ContDiff ℝ ∞ (fun p : ℝ × W => β p.1 p.2) ∧ (∀ w, β 0 w = w) ∧
      (∀ᶠ w in 𝓝 0, IsSolution Q (r / 3) fun t => β t w) ∧
      ∀ c, IsSolution Q (r / 3) c → ∀ t ∈ Icc (0 : ℝ) 1, c t = β t (c 0) := by
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1, 5 / 4, one_pos, by norm_num⟩
  let ψ : ContDiffBump (0 : W) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  let X : ℝ × W → ℝ × W := fun p => (φ p.1 * ψ p.2) • ((1 : ℝ), Q p)
  have hX1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball (0 : W) (r / 3), X (t, w) = (1, Q (t, w)) := by
    intro t ht w hw
    have h1 : φ t = 1 := φ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      show -(1 : ℝ) ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ 1
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have h2 : ψ w = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hw)
    simp only [X, h1, h2, one_mul, one_smul]
  have hXs : ContDiff ℝ ∞ X := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p.1 ∈ Ioo (-1 : ℝ) 2 ∧ p.2 ∈ ball (0 : W) r
    · exact ((φ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)).contDiffAt.smul
        (contDiffAt_const.prodMk (hQ p.1 hp.1 p.2 hp.2))
    · refine (contDiffAt_const (c := (0 : ℝ × W))).congr_of_eventuallyEq ?_
      have h1 : p ∉ closedBall (1 / 2 : ℝ) (5 / 4) ×ˢ closedBall (0 : W) (r / 2) := fun h => hp (by
        have h2 := Metric.mem_closedBall.1 h.1
        rw [Real.dist_eq, abs_le] at h2
        exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩,
          closedBall_subset_ball (half_lt_self hr) h.2⟩)
      filter_upwards [(isClosed_closedBall.prod isClosed_closedBall).isOpen_compl.mem_nhds h1]
        with q hq
      have h3 : φ q.1 * ψ q.2 = 0 := by
        by_contra hne
        exact hq ⟨Metric.mem_closedBall.2 (not_lt.1 fun h => left_ne_zero_of_mul hne
          (φ.zero_of_le_dist h.le)), Metric.mem_closedBall.2 (not_lt.1 fun h =>
            right_ne_zero_of_mul hne (ψ.zero_of_le_dist h.le))⟩
      simp only [X, h3, zero_smul]
  have hXc : HasCompactSupport X := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (1 / 2 : ℝ) (5 / 4)).prod (isCompact_closedBall (0 : W) (r / 2)))
      fun p hp => ?_
    have hne : φ p.1 * ψ p.2 ≠ 0 := fun h => hp (by simp only [X, h, zero_smul])
    exact ⟨Metric.mem_closedBall.2 (not_lt.1 fun h => left_ne_zero_of_mul hne
      (φ.zero_of_le_dist h.le)), Metric.mem_closedBall.2 (not_lt.1 fun h =>
        right_ne_zero_of_mul hne (ψ.zero_of_le_dist h.le))⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘd, -, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hXc hXs (by simp)
  -- solutions are curves of the flow
  have huniq : ∀ c, IsSolution Q (r / 3) c → ∀ t ∈ Icc (0 : ℝ) 1, Θ t (0, c 0) = (t, c t) := by
    intro c hc
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => (t, c t)) (X (t, c t)) t := fun t ht => by
      rw [hX1 t ht _ (hc t ht).1]
      exact (hasDerivAt_id t).prodMk (hc t ht).2
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => X) (s := fun _ => univ) (K := C)
      (fun _ _ => hC.lipschitzOnWith) (fun t _ => (hΘd t _).continuousAt.continuousWithinAt)
      (fun t _ => (hΘd t _).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (hΘ0 _)
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, Θ t (0, 0) = (t, 0) := huniq (fun _ => 0) fun t _ =>
    ⟨mem_ball_self (by positivity), by rw [h0]; exact hasDerivAt_const t 0⟩
  have hc : Continuous fun p : W × ℝ => Θ p.2 (0, p.1) := hΘ.continuous.comp
    (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
  refine ⟨fun t w => (Θ t (0, w)).2, contDiff_snd.comp (hΘ.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))), fun w => congrArg Prod.snd (hΘ0 _),
    ?_, fun c hc t ht => (congrArg Prod.snd (huniq c hc t ht)).symm⟩
  have h1 : ∀ᶠ w in 𝓝 (0 : W), ∀ t ∈ Icc (0 : ℝ) 1,
      (Θ t (0, w)).2 ∈ ball (0 : W) (r / 3) ∧ φ (Θ t (0, w)).1 = 1 := by
    refine FurtherTheory.Faithful.eventually_forall_Icc
      (p := fun p => (Θ p.2 (0, p.1)).2 ∈ ball (0 : W) (r / 3) ∧ φ (Θ p.2 (0, p.1)).1 = 1)
      fun t ht => ?_
    have h2 : Tendsto (fun p : W × ℝ => Θ p.2 (0, p.1)) (𝓝 (0, t)) (𝓝 (t, 0)) :=
      hc.tendsto' _ _ (hz t ht)
    have h3 : φ =ᶠ[𝓝 t] 1 := φ.eventuallyEq_one_of_mem_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      show -(1 : ℝ) < t - 1 / 2 ∧ t - 1 / 2 < 1
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact (((continuous_snd.tendsto _).comp h2).eventually (isOpen_ball.mem_nhds
      (mem_ball_self (by positivity)))).and (((continuous_fst.tendsto _).comp h2).eventually h3)
  filter_upwards [h1] with w hw t ht
  -- the first component is the time
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => Θ s (0, w))
      ((1 : ℝ), Q (Θ t (0, w))) t := fun t ht => by
    have h3 : X (Θ t (0, w)) = (1, Q (Θ t (0, w))) := by
      simp only [X, (hw t ht).2, ψ.one_of_mem_closedBall (ball_subset_closedBall (hw t ht).1),
        one_mul, one_smul]
    exact h3 ▸ hΘd t (0, w)
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, (Θ t (0, w)).1 = t := by
    have h4 : ∀ t ∈ Icc (0 : ℝ) 1, (Θ t (0, w)).1 - t = (Θ 0 (0, w)).1 - 0 := by
      refine constant_of_has_deriv_right_zero (fun t ht => ?_) fun t ht => ?_
      · exact ((hasFDerivAt_fst.comp_hasDerivAt t (h2 t ht)).sub
          (hasDerivAt_id t)).continuousAt.continuousWithinAt
      · have h5 := (hasFDerivAt_fst.comp_hasDerivAt t (h2 t (Ico_subset_Icc_self ht))).sub
          (hasDerivAt_id t)
        simp only [ContinuousLinearMap.coe_fst', sub_self] at h5
        exact h5.hasDerivWithinAt
    intro t ht
    have h5 := h4 t ht
    rw [hΘ0, sub_self, sub_eq_zero] at h5
    exact h5
  refine ⟨(hw t ht).1, ?_⟩
  have h4 := hasFDerivAt_snd.comp_hasDerivAt t (h2 t ht)
  have h5 : Θ t (0, w) = (t, (Θ t (0, w)).2) := Prod.ext (h3 t ht) rfl
  rw [h5] at h4
  exact h4

end LaszloCone

end
