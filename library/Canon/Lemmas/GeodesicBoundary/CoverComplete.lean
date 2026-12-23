/-
Coverings of complete spaces are complete for the lifted path metric.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Coverings of complete spaces

Let `p : E → M` be a covering map between metric spaces that does not increase distances, and let
two points of `E` at distance less than `r` be joined by a path in the ball of radius `r` about the
first.  If `M` is complete then so is `E`.

* `ComparisonTheorems.GeodesicBoundary.completeSpace_of_isCoveringMap`.
-/

open Set Metric Filter Topology

namespace ComparisonTheorems.GeodesicBoundary

/-- **A covering of a complete space is complete** when the covering map does not increase
distances and close points upstairs are joined by short paths. -/
theorem completeSpace_of_isCoveringMap {E M : Type*} [PseudoMetricSpace E] [PseudoMetricSpace M]
    [CompleteSpace M] {p : E → M} (hp : IsCoveringMap p) (hlip : ∀ x y, dist (p x) (p y) ≤ dist x y)
    (hpath : ∀ (x y : E) (r : ℝ), dist x y < r → ∃ γ : Path x y, ∀ t, dist x (γ t) < r) :
    CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hpu : CauchySeq fun n => p (u n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu ε hε
    exact ⟨N, fun n hn => (hlip _ _).trans_lt (hN n hn)⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hpu
  obtain ⟨hI, U, hyU, hU, -, H, hH⟩ := hp y
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU y hyU
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff'.1 hu (r / 2) (half_pos hr)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hu (r / 2) (half_pos hr)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hy (r / 2) (half_pos hr)
  set N := max N₂ N₃
  -- the later points lie on the sheet of `u N`
  have hsheet : ∀ n, N ≤ n → ∃ h : u n ∈ p ⁻¹' U, ∃ h' : u N ∈ p ⁻¹' U,
      (H ⟨u n, h⟩).2 = (H ⟨u N, h'⟩).2 := by
    intro n hn
    obtain ⟨γ, hγ⟩ := hpath (u N) (u n) (r / 2)
      (hN₂ N (le_max_left _ _) n ((le_max_left _ _).trans hn))
    have hmem : ∀ t, γ t ∈ p ⁻¹' U := fun t => hrU (by
      have h1 := hlip (u N) (γ t)
      have h2 := hN₃ N (le_max_right _ _)
      have h3 := dist_triangle_left (p (γ t)) y (p (u N))
      rw [mem_ball]
      linarith [hγ t])
    have hc : Continuous fun t => (H ⟨γ t, hmem t⟩).2 :=
      continuous_snd.comp (H.continuous.comp (γ.continuous.subtype_mk hmem))
    have h1 := hmem 1
    have h0 := hmem 0
    have e := PreconnectedSpace.constant inferInstance hc (x := 1) (y := 0)
    simp only [γ.source, γ.target] at h0 h1 e
    exact ⟨h1, h0, e⟩
  obtain ⟨hNU, _⟩ := hsheet N le_rfl
  set i := (H ⟨u N, hNU⟩).2
  have hcont : Continuous fun z : U => (H.symm (z, i) : E) :=
    continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  classical
  set w : ℕ → U := fun n => if h : p (u n) ∈ U then ⟨p (u n), h⟩ else ⟨y, hyU⟩
  have hw : ∀ n, ∀ h : p (u n) ∈ U, w n = ⟨p (u n), h⟩ := fun n h => dif_pos h
  have hlim : Tendsto w atTop (𝓝 ⟨y, hyU⟩) := by
    refine tendsto_subtype_rng.2 (hy.congr' ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨h, _⟩ := hsheet n hn
    rw [hw n h]
  refine ⟨H.symm (⟨y, hyU⟩, i), ((hcont.tendsto _).comp hlim).congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨h, _, e⟩ := hsheet n hn
  have e' : (w n, i) = H ⟨u n, h⟩ := Prod.ext (by
    rw [hw n h]
    exact Subtype.ext (hH ⟨u n, h⟩).symm) e.symm
  rw [Function.comp_apply, e', H.symm_apply_apply]

end ComparisonTheorems.GeodesicBoundary
