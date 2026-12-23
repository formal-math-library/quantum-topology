/-
Balls carried to a CAT(0) space by a chart.
-/
import Canon.Lemmas.Geometry.CATZero.Midpoint

/-!
# Charts in CAT(0) spaces

A ball that two mutually inverse maps, neither increasing distances, carry to a ball of a space
with the midpoint inequality has this inequality itself.

## Main results

* `Metric.IsCATZeroSet.ball_of_chart`: the inequality in a ball with a chart.
-/

open Set

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- **A ball with a chart in a space with the midpoint inequality has this inequality.** -/
theorem IsCATZeroSet.ball_of_chart (hY : IsCATZeroSet (univ : Set Y)) {φ : X → Y} {ψ : Y → X}
    {x : X} {r : ℝ} (hφ : ∀ p ∈ ball x r, ∀ q ∈ ball x r, dist (φ p) (φ q) ≤ dist p q)
    (hψ : ∀ y ∈ ball (φ x) r, ∀ z ∈ ball (φ x) r, dist (ψ y) (ψ z) ≤ dist y z)
    (hψφ : ∀ p ∈ ball x r, ψ (φ p) = p) (hφψ : ∀ y ∈ ball (φ x) r, φ (ψ y) = y) :
    IsCATZeroSet (ball x r) := by
  have maps : ∀ p ∈ ball x r, φ p ∈ ball (φ x) r := fun p hp => by
    rw [mem_ball] at hp ⊢
    exact (hφ p hp x (mem_ball_self (dist_nonneg.trans_lt hp))).trans_lt hp
  have iso : ∀ p ∈ ball x r, ∀ q ∈ ball x r, dist (φ p) (φ q) = dist p q := fun p hp q hq =>
    le_antisymm (hφ p hp q hq) <| by
      simpa only [hψφ p hp, hψφ q hq] using hψ _ (maps p hp) _ (maps q hq)
  have back : ∀ y ∈ ball (φ x) r, ψ y ∈ ball x r := fun y hy => by
    have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hy)
    have := hψ y hy (φ x) (mem_ball_self hr)
    rw [hψφ x (mem_ball_self hr)] at this
    exact mem_ball.2 (this.trans_lt (mem_ball.1 hy))
  refine ⟨fun y hy z hz => ?_, fun p hp y hy z hz m hm hmid => ?_⟩
  · obtain ⟨m, -, hm⟩ := hY.exists_midpoint (φ y) trivial (φ z) trivial
    have hr : 0 ≤ r := dist_nonneg.trans (mem_ball.1 hy).le
    have hmem : m ∈ ball (φ x) r := by
      refine mem_ball'.2 (lt_of_pow_lt_pow_left₀ 2 hr ?_)
      linarith [hY.sq_dist_le (φ x) trivial (φ y) trivial (φ z) trivial m trivial hm,
        pow_lt_pow_left₀ (mem_ball'.1 (maps y hy)) dist_nonneg two_ne_zero,
        pow_lt_pow_left₀ (mem_ball'.1 (maps z hz)) dist_nonneg two_ne_zero,
        sq_nonneg (dist (φ y) (φ z))]
    refine ⟨ψ m, back m hmem, ?_, ?_⟩
    · rw [← iso y hy _ (back m hmem), ← iso y hy z hz, hφψ m hmem, hm.1]
    · rw [← iso _ (back m hmem) z hz, ← iso y hy z hz, hφψ m hmem, hm.2]
  · have := hY.sq_dist_le (φ p) trivial (φ y) trivial (φ z) trivial (φ m) trivial
      ⟨by rw [iso y hy m hm, iso y hy z hz, hmid.1], by rw [iso m hm z hz, iso y hy z hz, hmid.2]⟩
    rwa [iso p hp m hm, iso p hp y hy, iso p hp z hz, iso y hy z hz] at this

end Metric
