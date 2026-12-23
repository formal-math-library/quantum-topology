/-
Components of links of the torus lift to the plane with a primitive period.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lifting the components of a link of the torus

A component of a link of the torus `Circle × Circle` is a smooth simple closed curve.  Through
the covering `(x, y) ↦ (exp (2πi x), exp (2πi y))` of the torus by the plane it lifts to a
smooth curve `c : ℝ → ℝ × ℝ` with `c (s + 1) = c s + (p, q)` for a pair of integers `(p, q)`,
the class of the curve, which is zero or primitive.

## Main results

* `Manifold.contMDiff_of_circleExp_comp`: a continuous real function whose exponential is a
  smooth map to the circle is smooth.
-/

open scoped Manifold ContDiff Topology
open Real

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A continuous lift through `Circle.exp` of a `C^n` map to the circle is `C^n`: near each
point it is a branch of the argument of the map, up to a constant. -/
theorem contMDiff_of_circleExp_comp {n : ℕ∞ω} {F : N → ℝ} (hF : Continuous F)
    (h : ContMDiff J (𝓡 1) n fun x => Circle.exp (F x)) : ContMDiff J 𝓘(ℝ, ℝ) n F := by
  intro x₀
  set z₀ : Circle := Circle.exp (F x₀) with hz₀
  have hG : ContMDiffAt J 𝓘(ℝ, ℝ) n (fun x => circleSection z₀ (Circle.exp (F x))) x₀ :=
    (contMDiffAt_circleSection z₀).comp x₀ (h x₀)
  set c : ℝ := circleSection z₀ z₀ - F x₀ with hc
  have hG' : ContMDiffAt J 𝓘(ℝ, ℝ) n (fun x => circleSection z₀ (Circle.exp (F x)) - c) x₀ :=
    hG.sub contMDiffAt_const
  refine hG'.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun x => circleSection z₀ (Circle.exp (F x)) - c - F x) x₀ :=
    hG'.continuousAt.sub hF.continuousAt
  have h0 : circleSection z₀ (Circle.exp (F x₀)) - c - F x₀ = 0 := by
    rw [hc, ← hz₀]
    ring
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hev : ∀ᶠ x in 𝓝 x₀, |circleSection z₀ (Circle.exp (F x)) - c - F x| < 2 * π := by
    have := hcont.tendsto.abs
    rw [h0, abs_zero] at this
    exact this.eventually (gt_mem_nhds hpi)
  have hexpc : Circle.exp c = 1 := by
    rw [hc, Circle.exp_sub, circleExp_circleSection, ← hz₀, div_self']
  filter_upwards [hev] with x hx
  have hexp : Circle.exp (circleSection z₀ (Circle.exp (F x)) - c) = Circle.exp (F x) := by
    rw [Circle.exp_sub, circleExp_circleSection, hexpc, div_one]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  have hm0 : m = 0 := by
    have h1 : |(m : ℝ) * (2 * π)| < 2 * π := by
      have : circleSection z₀ (Circle.exp (F x)) - c - F x = m * (2 * π) := by linarith
      rwa [this] at hx
    rw [abs_mul, abs_of_pos hpi] at h1
    have h2 : |(m : ℝ)| < 1 := by
      by_contra hge
      push Not at hge
      nlinarith
    have h3 : |m| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 h3
  rw [hm0] at hm
  simp at hm
  linarith

end FurtherProofs.RationalSurgery.Manifold
