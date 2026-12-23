/-
Points on the two sides of a leaf, told from their distances.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Separating
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Which side of a leaf

As the vertical distance is additive across a complete leaf, distances decide on which side of the
leaf a point lies: a point which is closer to a point of one side than the leaf is on that side,
and so is a point whose distances from two separated points differ by more than those of the leaf.
Any two points at a positive distance are separated by a complete leaf with a margin.

* `FurtherTheorems.PseudoAnosov.mem_side_of_vdist_lt`, `mem_side_of_sub_lt`: the two criteria.
* `FurtherTheorems.PseudoAnosov.exists_separating`: a separating leaf with a margin.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {l m : ℝ → X} {U W : Set X} {x y z : X}

section

variable [PreconnectedSpace X]

/-- The points of a horizontal leaf have the same distance from every point. -/
theorem vdist_leaf (hl : D.IsHSeg l univ) (x : X) (hy : y ∈ range l) (t : ℝ) :
    vdist D x y = vdist D x (l t) := by
  obtain ⟨s, rfl⟩ := hy
  have h := abs_vdist_sub_le D x (l s) (l t)
  rw [vdist_hseg hl ordConnected_univ (mem_univ _) (mem_univ _)] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- Across a leaf, or on it, the vertical distance is additive. -/
theorem vdist_eq_add_of_notMem (hl : D.IsHSeg l univ) (h : IsSidePair (range l) U W) (hx : x ∈ U)
    (hy : y ∉ U) (t : ℝ) : vdist D x y = vdist D x (l t) + vdist D (l t) y := by
  by_cases hyl : y ∈ range l
  · rw [vdist_leaf hl x hyl t, vdist_leaf hl (l t) hyl t, vdist_self, add_zero]
  · exact vdist_eq_add hl h hx ((h.union_eq.symm.subset hyl).resolve_left hy) t

/-- A point closer to a point of a side than the leaf is on that side. -/
theorem mem_side_of_vdist_lt (hl : D.IsHSeg l univ) (h : IsSidePair (range l) U W) (hx : x ∈ U)
    {t : ℝ} (hlt : vdist D x y < vdist D x (l t)) : y ∈ U := by
  by_contra hy
  rw [vdist_eq_add_of_notMem hl h hx hy t] at hlt
  linarith [vdist_nonneg D (l t) y]

/-- A point whose distances from two separated points differ by more than those of the leaf is on
the side of the closer one. -/
theorem mem_side_of_sub_lt (hl : D.IsHSeg l univ) (h : IsSidePair (range l) U W) (hx : x ∈ U)
    {t : ℝ} (hlt : vdist D (l t) y - vdist D (l t) x < vdist D z y - vdist D z x) : z ∈ U := by
  by_contra hz
  have h1 := vdist_eq_add_of_notMem hl h hx hz t
  have h2 := vdist_triangle D z (l t) y
  rw [vdist_comm D z (l t)] at h2
  rw [vdist_comm D z x, vdist_comm D (l t) x] at hlt
  linarith

end

/-- The regular points are dense. -/
theorem exists_regular_mem (D : FlatCover G X) (x : X) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ y ∈ N, ∀ q, D.point q ≠ some y := by
  by_cases hx : ∀ q, D.point q ≠ some x
  · exact ⟨x, mem_of_mem_nhds hN, hx⟩
  push Not at hx
  obtain ⟨q, hq⟩ := hx
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[quarterDisc D.radius] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with t ht using ofReal_mem_quarterDisc ht
  obtain ⟨t, ht, htr⟩ := (((D.tendsto_point q x hq 0).comp h1).eventually hN |>.and
    (Ioo_mem_nhdsGT D.radius_pos)).exists
  exact ⟨_, ht, fun q' hq' => D.quarter_ne_point q 0 (ofReal_mem_quarterDisc htr) hq' rfl⟩

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Separation with a margin.** Two points farther apart than `2 ρ` are separated by a complete
leaf farther than `ρ` from both. -/
theorem exists_separating (P : D.IsIrreducible) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : 2 * ρ < vdist D x y) :
    ∃ l U W, D.IsHSeg l univ ∧ IsSidePair (range l) U W ∧ x ∈ U ∧ y ∈ W ∧
      ρ < vdist D (l 0) x ∧ ρ < vdist D (l 0) y := by
  set δ := (vdist D x y - 2 * ρ) / 4 with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 h) (by norm_num)
  obtain ⟨x', hx', hreg⟩ := exists_regular_mem D x (eventually_vdist_le D x hδ0)
  change vdist D x' x ≤ δ at hx'
  obtain ⟨E, hE, hsep⟩ := exists_countable_separating P hreg
  have h1 := vdist_triangle D x x' y
  rw [vdist_comm D x x'] at h1
  obtain ⟨r, hr, hrE⟩ := ((Set.Countable.dense_compl ℝ hE).exists_between
    (show ρ + δ < ρ + 2 * δ by linarith))
  obtain ⟨l, U, W, hl, hs, hxU, hyW, hlr⟩ := hsep y r ⟨by linarith [hrE.1], by
    linarith [hrE.2]⟩ hr
  have hxU' : x ∈ U := mem_side_of_vdist_lt hl hs hxU (t := 0) (by rw [hlr]; linarith [hrE.1])
  refine ⟨l, U, W, hl, hs, hxU', hyW, ?_, ?_⟩
  · have := vdist_triangle D x' x (l 0)
    rw [vdist_comm D (l 0) x]
    linarith [hrE.1]
  · have := vdist_eq_add hl hs hxU hyW 0
    linarith [hrE.2]

end FurtherTheorems.PseudoAnosov
