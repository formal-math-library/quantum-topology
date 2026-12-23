import Canon.Lemmas.Geometry.Metric.HypConvex.LocalGeodesic
import Canon.Published2.Metric.Geodesic

/-!
# Local geodesics: the two definitions agree

The proofs on hyperbolic spaces take a local geodesic as a map on the real line with a condition on
an interval `[a, b]`.  The official notion is one of maps on the interval.

## Main results

* `Published2.Links.Metric.hasSpeedOn_iff`: local geodesics of given speed.
* `Published2.Links.Metric.isGeoOn_iff`: local geodesics.
-/

open Set Topology
open scoped NNReal

namespace Published2.Links.Metric

variable {X : Type*} [MetricSpace X] (c : ℝ → X) (a b : ℝ)

/-- **Local geodesics of given speed.**  A map on the line has speed `v` on `[a, b]` in the proofs
exactly when its restriction to `[a, b]` is a local geodesic of speed `v`. -/
theorem hasSpeedOn_iff (v : ℝ≥0) :
    HypConvex.HasSpeedOn c v a b ↔ Metric.IsLocalGeodesicWith v ((Icc a b).domRestrict c) := by
  constructor
  · intro h t
    obtain ⟨δ, hδ, hd⟩ := h t t.2
    exact ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ, fun s hs s' hs' => hd s s.2 s' s'.2 hs hs'⟩
  · intro h t ht
    obtain ⟨U, hU, hd⟩ := h ⟨t, ht⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨δ, hδ, fun s hs s' hs' h1 h2 => hd ⟨s, hs⟩ (hball h1) ⟨s', hs'⟩ (hball h2)⟩

/-- **Local geodesics.**  A map on the line is a local geodesic on `[a, b]` in the proofs exactly
when its restriction to `[a, b]` is a local geodesic of some speed. -/
theorem isGeoOn_iff :
    HypConvex.IsGeoOn c a b ↔ ∃ v, Metric.IsLocalGeodesicWith v ((Icc a b).domRestrict c) :=
  ⟨fun ⟨L, hL, h⟩ => ⟨⟨L, hL⟩, (hasSpeedOn_iff c a b ⟨L, hL⟩).1 h⟩,
    fun ⟨v, h⟩ => ⟨v, v.2, (hasSpeedOn_iff c a b v).2 h⟩⟩

/-- There is no negative speed, except on an interval with at most one point. -/
theorem hasSpeedOn_of_neg_iff {L : ℝ} (hL : L < 0) : HypConvex.HasSpeedOn c L a b ↔ b ≤ a := by
  refine ⟨fun h => not_lt.1 fun hab => ?_, fun h t _ => ⟨1, one_pos, fun s hs s' hs' _ _ => ?_⟩⟩
  · obtain ⟨δ, hδ, hd⟩ := h a ⟨le_rfl, hab.le⟩
    have hm : 0 < min (δ / 2) (b - a) := lt_min (half_pos hδ) (sub_pos.2 hab)
    have h1 := hd (a + min (δ / 2) (b - a))
      ⟨by linarith, by linarith [min_le_right (δ / 2) (b - a)]⟩ a ⟨le_rfl, hab.le⟩ (by
        rw [add_sub_cancel_left, abs_of_pos hm]
        linarith [min_le_left (δ / 2) (b - a)]) (by simpa)
    rw [add_sub_cancel_left, abs_of_pos hm] at h1
    exact absurd h1 ((mul_neg_of_neg_of_pos hL hm).trans_le dist_nonneg).ne'
  · rw [le_antisymm (hs.2.trans (h.trans hs'.1)) (hs'.2.trans (h.trans hs.1))]
    simp

end Published2.Links.Metric
