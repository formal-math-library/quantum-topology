/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Homfly.FramedSkein.SmoothingBands
import Canon.Lemmas.Skein.Fibred.SkeinPosition
import Canon.Lemmas.Skein.OrientedCrossing
import Canon.Lemmas.Skein.SmoothingTransfer

/-!
# The oriented smoothing of a crossing

A crossing of framed oriented links of a three-manifold at which the same side of the bands is up
on both strands has an oriented smoothing: there is a framed oriented link which completes a
crossing change at it to a skein triple.

## Main results

* `Skein.IsSidedCrossingChange.exists_isFramedSkeinTriple`: the skein triple of a crossing change.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere (zeroArcs crossBox)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M]

/-- **The skein triple of a crossing change.**  A crossing change with the same side of the bands
up is completed by an oriented smoothing to a skein triple. -/
theorem IsSidedCrossingChange.exists_isFramedSkeinTriple [T2Space M] [FiniteDimensional ℝ E]
    {o : Manifold.Orientation I M} {n : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    (h : IsSidedCrossingChange o bp bm) :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → M), IsBandFamily I bz ∧
      Homfly.IsFramedSkeinTriple o bp bm bz := by
  obtain ⟨φ, i, j, t₁, c₁, t₂, c₂, hball, hp, hm, hc₁, hc₂, hi, hj, hinter, hout⟩ := h
  obtain ⟨m, bz, hz, hset, -, h1, h2⟩ := exists_bands_of_oriented_smoothing hp hball hc₁ hc₂
    (fun x hx s hs => (hi x hx s hs).1) (fun y hy s hs => (hj y hy s hs).1) hinter
  refine ⟨m, bz, hz, φ, hball, hp, hm, hz, ⟨i, t₁, c₁, 1, hc₁, abs_one, hi⟩,
    ⟨j, t₂, c₂, -1, hc₂, by simp, hj⟩, hinter, hout, ?_, ?_, h1, h2⟩
  · rw [hset, union_inter_distrib_right, sdiff_inter_self, empty_union]
    exact inter_eq_left.2 (image_mono inter_subset_right)
  · rw [hset, union_sdiff_distrib, sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]

end Skein
