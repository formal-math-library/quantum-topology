/-
Complete locally compact length spaces are proper.
-/
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Hopf–Rinow theorem for metric spaces

A metric space has *points between* when two points at distance less than `s + t` have a point at
distance less than `s` from the first and less than `t` from the second.  This holds when the
distance is the infimum of the lengths of paths.  A complete and locally compact space with this
property has compact closed balls (Hopf–Rinow, Cohn-Vossen).

* `ComparisonTheorems.GeodesicBoundary.HasPointsBetween`: the property.
* `ComparisonTheorems.GeodesicBoundary.HasPointsBetween.properSpace`: closed balls are compact.
-/

open Set Metric Filter

namespace ComparisonTheorems.GeodesicBoundary

/-- Two points at distance less than `s + t` have a point at distance less than `s` from the first
and less than `t` from the second. -/
def HasPointsBetween (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (s t : ℝ), 0 < s → 0 < t → dist x y < s + t → ∃ z, dist x z < s ∧ dist z y < t

variable {X : Type*} [PseudoMetricSpace X]

/-- In a space with points between, two points have approximate midpoints. -/
theorem HasPointsBetween.exists_approx_midpoint (h : HasPointsBetween X) (y z : X) {ε : ℝ}
    (hε : 0 < ε) : ∃ m, dist y m ≤ dist y z / 2 + ε ∧ dist m z ≤ dist y z / 2 + ε := by
  have h0 := dist_nonneg (x := y) (y := z)
  obtain ⟨m, h1, h2⟩ := h y z (dist y z / 2 + ε) (dist y z / 2 + ε) (by linarith) (by linarith)
    (by linarith)
  exact ⟨m, h1.le, h2.le⟩

/-- **The Hopf–Rinow theorem for metric spaces.** A complete and locally compact space with points
between has compact closed balls. -/
theorem HasPointsBetween.properSpace [CompleteSpace X] [WeaklyLocallyCompactSpace X]
    (h : HasPointsBetween X) : ProperSpace X := by
  refine ⟨fun p R => ?_⟩
  -- a compact ball has a compact ball of larger radius around it
  have hstep : ∀ r, 0 < r → IsCompact (closedBall p r) → ∃ δ > 0,
      IsCompact (closedBall p (r + δ)) := by
    intro r hr hc
    obtain ⟨K, hK, hrK⟩ := exists_compact_superset hc
    obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open isOpen_interior hrK
    refine ⟨δ / 2, half_pos hδ, hK.closure.of_isClosed_subset isClosed_closedBall fun y hy => ?_⟩
    rw [mem_closedBall, dist_comm] at hy
    obtain ⟨z, hz, hzy⟩ := h p y r δ hr hδ (by linarith)
    refine subset_closure (interior_subset (hsub (mem_cthickening_of_dist_le y z δ _ ?_ ?_)))
    · rw [mem_closedBall, dist_comm]
      exact hz.le
    · rw [dist_comm]
      exact hzy.le
  -- a limit of compact balls is compact
  have hlim : ∀ r, 0 < r → (∀ s < r, IsCompact (closedBall p s)) → IsCompact (closedBall p r) := by
    intro r hr hs
    refine TotallyBounded.isCompact_of_isClosed (Metric.totallyBounded_iff.2 fun ε hε => ?_)
      isClosed_closedBall
    set d := min (ε / 4) (r / 2)
    have hd : 0 < d := lt_min (by linarith) (half_pos hr)
    have hd1 : d ≤ ε / 4 := min_le_left _ _
    have hd2 : d ≤ r / 2 := min_le_right _ _
    obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1
      (hs (r - d) (by linarith)).totallyBounded (ε / 4) (by linarith)
    refine ⟨t, htf, fun y hy => ?_⟩
    rw [mem_closedBall, dist_comm] at hy
    obtain ⟨z, hz, hzy⟩ := h p y (r - d) (2 * d) (by linarith) (by linarith) (by linarith)
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hcov (show z ∈ closedBall p (r - d) by
      rw [mem_closedBall, dist_comm]; exact hz.le))
    refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [mem_ball] at hzc ⊢
    have := dist_triangle_left y c z
    linarith
  -- small balls are compact
  have h0 : ∃ r > 0, IsCompact (closedBall p r) := by
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds p
    obtain ⟨c, hc, hcK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hKn
    exact ⟨c, hc, hK.closure.of_isClosed_subset isClosed_closedBall (hcK.trans subset_closure)⟩
  by_contra hR
  obtain ⟨r₀, hr₀, hr₀c⟩ := h0
  set S : Set ℝ := {r | IsCompact (closedBall p r)} with hS
  have hmono : ∀ r s, r ≤ s → IsCompact (closedBall p s) → IsCompact (closedBall p r) :=
    fun r s hrs hc => hc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hrs)
  have hbdd : BddAbove S := ⟨R, fun r hr => le_of_not_gt fun hlt => hR (hmono R r hlt.le hr)⟩
  have hpos : 0 < sSup S := hr₀.trans_le (le_csSup hbdd hr₀c)
  have hsup : IsCompact (closedBall p (sSup S)) := hlim _ hpos fun s hs => by
    obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀c⟩ hs
    exact hmono s r hsr.le hr
  obtain ⟨δ, hδ, hδc⟩ := hstep _ hpos hsup
  linarith [le_csSup hbdd hδc]

end ComparisonTheorems.GeodesicBoundary
