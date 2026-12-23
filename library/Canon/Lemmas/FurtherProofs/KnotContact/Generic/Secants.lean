/-
Short secants of immersed curves in space are not normal to the curve.
-/
import Canon.KnotContact.Conormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Short secants

A short secant of an immersed curve in space is not normal to the curve at its ends, uniformly in
a family of curves.

## Main results

* `KnotContact.hasDerivAt_partial`: the derivative of the members of a family.
* `KnotContact.eventually_inner_ne_zero`: short secants are not normal to the curve.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : E × ℝ → Space}

/-- The derivative of the members of a smooth family of curves. -/
theorem hasDerivAt_partial (hγ : ContDiff ℝ ∞ γ) (x : E × ℝ) :
    HasDerivAt (fun r => γ (x.1, r)) (fderiv ℝ γ x (0, 1)) x.2 :=
  ((hγ.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))

/-- **Short secants.** Near an immersed point short secants are not normal to the curve, also in
families. -/
theorem eventually_inner_ne_zero (hγ : ContDiff ℝ ∞ γ) {e : E} {s : ℝ}
    (h : deriv (fun r => γ (e, r)) s ≠ 0) :
    ∀ᶠ x : E × ℝ × ℝ in 𝓝 (e, s, s), x.2.1 ≠ x.2.2 →
      ⟪γ (x.1, x.2.1) - γ (x.1, x.2.2), deriv (fun r => γ (x.1, r)) x.2.1⟫ ≠ 0 := by
  have hd (x : E) (r : ℝ) : deriv (fun r => γ (x, r)) r = fderiv ℝ γ (x, r) (0, 1) :=
    (hasDerivAt_partial hγ (x, r)).deriv
  simp only [hd] at h ⊢
  have hc := hγ.continuous_fderiv (by simp)
  have hp : ∀ᶠ x : E × ℝ × ℝ in 𝓝 (e, s, s),
      0 < ⟪fderiv ℝ γ (x.1, x.2.1) (0, 1), fderiv ℝ γ (x.1, x.2.2) (0, 1)⟫ := by
    refine ContinuousAt.eventually_lt continuousAt_const (Continuous.continuousAt ?_)
      (real_inner_self_pos.2 h)
    fun_prop
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff_ball.1 hp
  filter_upwards [Metric.ball_mem_nhds _ hε] with x hx hne
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx hp
  have hm : StrictMonoOn (fun r => ⟪γ (x.1, r), fderiv ℝ γ (x.1, x.2.1) (0, 1)⟫)
      (Metric.ball s ε) := by
    have hd' (r : ℝ) := (hasDerivAt_partial hγ (x.1, r)).inner ℝ
      (hasDerivAt_const r (fderiv ℝ γ (x.1, x.2.1) (0, 1)))
    refine strictMonoOn_of_deriv_pos (convex_ball _ _)
      (fun r _ => (hd' r).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [(hd' r).deriv, inner_zero_right, zero_add]
    exact hp (x.1, r, x.2.1) ⟨hx.1, Metric.mem_ball.1 (interior_subset hr), hx.2.1⟩
  rw [inner_sub_left, sub_ne_zero]
  exact fun h => hne (hm.injOn hx.2.1 hx.2.2 h)

end KnotContact

end
