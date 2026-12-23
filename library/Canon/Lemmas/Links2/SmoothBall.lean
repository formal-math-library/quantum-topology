/-
Balls isometric to balls of hyperbolic space.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# Balls isometric to balls of hyperbolic space

Every point of a ball that is isometric to a ball of hyperbolic space is the centre of such a ball.

## Main results

* `Published2.ConeManifold.exists_smaller_ball`.
-/

open Hyperbolic Metric

namespace Published2.ConeManifold

/-- Every point of a ball that is isometric to a ball of hyperbolic space is the centre of such a
ball. -/
theorem exists_smaller_ball {Y : Type*} [MetricSpace Y] {y a : Y} {ε : ℝ} {f : Y → UpperHalfSpace}
    (hf : ∀ a ∈ ball y ε, ∀ b ∈ ball y ε, dist (f a) (f b) = dist a b)
    (hf' : f '' ball y ε = ball (f y) ε) (ha : a ∈ ball y ε) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ b ∈ ball a δ, ∀ c ∈ ball a δ, dist (f b) (f c) = dist b c) ∧
      f '' ball a δ = ball (f a) δ := by
  have hy : y ∈ ball y ε := mem_ball_self (dist_nonneg.trans_lt ha)
  have hs : ball a (ε - dist a y) ⊆ ball y ε := ball_subset_ball' (by linarith)
  refine ⟨ε - dist a y, sub_pos.2 ha, fun b hb c hc => hf b (hs hb) c (hs hc),
    Set.Subset.antisymm ?_ fun q hq => ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    rw [mem_ball, hf b (hs hb) a ha]
    exact hb
  · have h : q ∈ ball (f y) ε := ball_subset_ball' (by rw [hf a ha y hy]; linarith) hq
    rw [← hf'] at h
    obtain ⟨b, hb, rfl⟩ := h
    rw [mem_ball, hf b hb a ha] at hq
    exact ⟨b, hq, rfl⟩

end Published2.ConeManifold
