/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hyperbolic.PathDistance
import Canon.Lemmas.Hyperbolic.PathDistanceTopology

/-!
# The region above a horosphere is not complete

The region of hyperbolic space above the horosphere of height `1`, with the distance of its
paths, is a hyperbolic manifold that is not complete: a sequence of the vertical axis descending
to the horosphere is a Cauchy sequence without a limit in the region.

## Main results

* `Hyperbolic.Space.not_completeSpace_openStructure_horoball`: the region is not complete.
-/

open Set Topology Filter
open scoped ENNReal

noncomputable section

namespace Hyperbolic.Space

open HalfSpaceModel

/-- The region above the horosphere of height `1` is not complete for its distance. -/
theorem not_completeSpace_openStructure_horoball (n : ℕ) :
    ¬ CompleteSpace (openStructure (d := n + 1) (U := {p : HalfSpaceModel n | 1 < p.height})
      (isOpen_lt continuous_const continuous_height)).Metrized := by
  intro hcomp
  have hU : IsOpen {p : HalfSpaceModel n | 1 < p.height} :=
    isOpen_lt continuous_const continuous_height
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 + 1 / (k + 1) := fun k => by positivity
  have hmem : ∀ k : ℕ, axisPoint n (1 + 1 / (k + 1)) (hpos k) ∈
      {p : HalfSpaceModel n | 1 < p.height} := fun k => by
    change 1 < (axisPoint n _ (hpos k)).height
    rw [height_axisPoint]
    linarith [show (0 : ℝ) < 1 / (k + 1) by positivity]
  let u : ℕ → (openStructure (d := n + 1) hU).Metrized :=
    fun k => (⟨_, hmem k⟩ : {p : HalfSpaceModel n | 1 < p.height})
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : CauchySeq u := by
    have hc := hlim.cauchySeq
    rw [EMetric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun j hj k hk => lt_of_le_of_lt ?_ (hN j hj k hk)⟩
    have hseg : ∀ t, segment (axisPoint n _ (hpos j)) (axisPoint n _ (hpos k)) t ∈
        {p : HalfSpaceModel n | 1 < p.height} :=
      fun t => lt_of_lt_of_le (lt_min (hmem j) (hmem k)) (min_height_le_segment _ _ t)
    refine (pathEDist_openStructure_le hU (x := ⟨_, hmem j⟩) (y := ⟨_, hmem k⟩) hseg).trans
      ((eVariationOn_segment_le _ _).trans ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_axisPoint_sub]
    exact div_le_self (abs_nonneg _) (le_min (hmem j).le (hmem k).le)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  let p : {p : HalfSpaceModel n | 1 < p.height} := q
  have hH : Tendsto (fun k => axisPoint n _ (hpos k)) atTop (𝓝 p.1) :=
    tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 hq) (fun _ => zero_le) fun k =>
        edist_le_pathEDist_ofLocalHomeomorph (d := n + 1)
          hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
          (⟨_, hmem k⟩ : {p : HalfSpaceModel n | 1 < p.height}) p)
  have hheight : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k + 1)) atTop (𝓝 p.1.height) :=
    ((continuous_height.tendsto p.1).comp hH).congr fun k => height_axisPoint (hpos k)
  exact (p.2 : (1 : ℝ) < p.1.height).ne' (tendsto_nhds_unique hheight hlim)

end Hyperbolic.Space

end
