/-
Properties that hold near a point because they hold near it along every smooth curve.
-/
import Canon.Lemmas.LowDimensionalTopology.Boman.SpecialCurve

/-!
# Neighbourhoods by smooth curves

A smooth curve can be laid through infinitely many points of every convergent sequence.  So a
property holds near a point when it holds along every smooth curve through the point for all times
near the one at which the curve is there.

## Main results

* `FurtherTheory.FloerNaturality.eventually_nhds_of_forall_curve`
-/

open Filter Topology
open scoped ContDiff

namespace FurtherTheory.FloerNaturality

/-- **A property that holds near a point along every smooth curve holds near the point.** -/
theorem eventually_nhds_of_forall_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : E} {p : E → Prop}
    (h : ∀ c : ℝ → E, ContDiff ℝ ∞ c → c 0 = x → ∀ᶠ t in 𝓝 0, p (c t)) : ∀ᶠ y in 𝓝 x, p y := by
  by_contra hn
  obtain ⟨y, hy, hyp⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
  have hfast : ∀ n : ℕ, ∃ k, ‖y k - x‖ ≤ ((2 : ℝ) ^ (n * n))⁻¹ := fun n => by
    have h1 : ∀ᶠ k in atTop, dist (y k) x < ((2 : ℝ) ^ (n * n))⁻¹ :=
      (Metric.tendsto_nhds.1 hy) _ (by positivity)
    exact h1.exists.imp fun k hk => (dist_eq_norm (y k) x) ▸ hk.le
  choose φ hφ using hfast
  obtain ⟨c, hc, hc0, hcn⟩ := LowDimensionalTopology.Boman.exists_smooth_curve_through x
    (d := fun n => y (φ n) - x) (a := fun _ => 0) fun k => by
      refine LowDimensionalTopology.Boman.summable_two_pow_mul_inv k (fun n => by positivity) (C := 1)
        fun n => ?_
      rw [norm_zero, add_zero, one_mul]
      exact hφ n
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨n, hn⟩ := (ht.eventually (h c hc hc0)).exists
  have h2 := (hcn n).self_of_nhds
  rw [add_zero, smul_zero, add_zero, add_sub_cancel] at h2
  exact hyp (φ n) (h2 ▸ hn)

end FurtherTheory.FloerNaturality
