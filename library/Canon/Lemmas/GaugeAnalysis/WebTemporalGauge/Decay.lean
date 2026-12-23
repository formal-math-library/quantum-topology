/-
Exponentially small paths of pairs on a bifold by their components.
-/
import Canon.Lemmas.Analysis.DecayOverTimes
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths

/-!
# Exponentially small paths by components

A path of pairs on a bifold is exponentially small exactly when its components decay at a common
rate.  So a smooth path that is exponentially small for far times is so on the half line.

## Main results

* `GaugeAnalysis.WebTemporalGauge.isExpSmall_iff`: the components.
* `GaugeAnalysis.WebTemporalGauge.isExpSmall_union`: further times.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb SmoothDecay

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {T : Set ℝ} {u : ℝ → FramePair A}

/-- A path of pairs is exponentially small exactly when its components decay at a common rate. -/
theorem isExpSmall_iff : IsExpSmall T u ↔ ∃ δ > 0, ∀ i,
    DecaysOver (A.domain i) T δ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) ∧
      ∀ μ, DecaysOver (A.domain i) T δ fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ := by
  refine exists_congr fun δ => and_congr_right fun _ => forall_congr' fun i => ?_
  constructor
  · refine fun h => ⟨fun C hCQ hC k => ?_, fun μ C hCQ hC k => ?_⟩ <;>
      obtain ⟨c, hc⟩ := h C hC hCQ k
    exacts [⟨c, fun t ht x hx => (hc t ht x hx).1⟩, ⟨c, fun t ht x hx => (hc t ht x hx).2 μ⟩]
  · rintro ⟨h, h'⟩ C hC hCQ k
    obtain ⟨c, hc0, hc⟩ := h.exists_nonneg hCQ hC k
    choose c' hc'0 hc' using fun μ => (h' μ).exists_nonneg hCQ hC k
    have hs : 0 ≤ ∑ μ, c' μ := Finset.sum_nonneg fun μ _ => hc'0 μ
    refine ⟨c + ∑ μ, c' μ, fun t ht x hx => ⟨(hc t ht x hx).trans ?_,
      fun μ => (hc' μ t ht x hx).trans ?_⟩⟩ <;>
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    · linarith
    · linarith [Finset.single_le_sum (f := c') (fun ν _ => hc'0 ν) (Finset.mem_univ μ)]

/-- A smooth path that is exponentially small over a set of times is so over a compact set of
further times. -/
theorem isExpSmall_union (hs : IsSmoothPath univ u) (h : IsExpSmall T u) {J : Set ℝ}
    (hJ : IsCompact J) : IsExpSmall (T ∪ J) u := by
  obtain ⟨δ, hδ, h⟩ := isExpSmall_iff.1 h
  exact isExpSmall_iff.2 ⟨δ, hδ, fun i =>
    ⟨(h i).1.union_isCompact isOpen_univ (A.isOpen_domain i) (hs i).1 hJ (subset_univ J),
      fun μ => ((h i).2 μ).union_isCompact isOpen_univ (A.isOpen_domain i) ((hs i).2 μ) hJ
        (subset_univ J)⟩⟩

/-- A smooth path that is exponentially small for far times is so on the half line. -/
theorem isExpSmall_half (hs : IsSmoothPath univ u) :
    (IsExpSmall (Iic (-1)) u → IsExpSmall (Iic 0) u) ∧
      (IsExpSmall (Ici 2) u → IsExpSmall (Ici 0) u) := by
  refine ⟨fun h => isExpSmall_mono (fun t ht => ?_) (isExpSmall_union hs h (isCompact_Icc (a := -1)
    (b := 0))), fun h => isExpSmall_mono (fun t ht => ?_) (isExpSmall_union hs h
      (isCompact_Icc (a := 0) (b := 2)))⟩
  · exact (le_total t (-1)).imp id fun h => ⟨h, ht⟩
  · exact (le_total 2 t).imp id fun h => ⟨ht, h⟩

end GaugeAnalysis.WebTemporalGauge

end
