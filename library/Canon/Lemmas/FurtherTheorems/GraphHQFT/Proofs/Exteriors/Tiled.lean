/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.Flow
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.Frontier
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface

/-!
# Surfaces in which a ribbon graph ends in tiles

A surface in the boundary of a manifold meets the thickened ribbon graph in tiles, the ends of the
boxes of arcs.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsTiled`: the graph ends in tiles of the surface.
* `FurtherTheory.GraphHQFT.tileVector`: the direction from the middle of a tile.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsTiled.pointsOut`: this direction points out of the
  thickened graph.
-/

open Set Filter Topology Manifold RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile)
open FieldTheoryResults.SurgeryHQFT (box)
open HQFTExterior (arcOuter)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W V : HQFT.Cobordism.{0} 2} {S ι : Type*} {tile : ι → ℝ × ℝ → S}

/-- **The ribbon graph ends in the tiles** of the surface `S` with the inclusion `i`: the surface
meets the thickened graph in free ends of arcs, with the coordinates of the tiles. -/
structure RibbonGraph.IsTiled (Γ : RibbonGraph W) (i : S → W.W) (tile : ι → ℝ × ℝ → S)
    (tip : ι → Fin Γ.arcs × Bool) : Prop where
  notMem_legs : ∀ a c top, tip a ∉ Γ.legs c top
  injective_tip : Function.Injective tip
  apply_tile : ∀ a, ∀ q ∈ unitTile,
    i (tile a q) = Γ.arc (tip a).1 (q.1, level (tip a).2, q.2)
  exists_tile_eq : ∀ m, i m ∈ Γ.body → ∃ a, ∃ q ∈ unitTile, tile a q = m

open scoped Classical in
/-- **The direction from the middle of a tile** to a point of a surface in a manifold, as a vector
in the chart at this point. -/
def tileVector (f : S → V.W) (tile : ι → ℝ × ℝ → S) (m : S) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  if h : ∃ x : ι × ℝ × ℝ, x.2 ∈ unitTile ∧ tile x.1 x.2 = m then
    derivWithin (fun t : ℝ => extChartAt (𝓡∂ (2 + 1)) (f m)
      (f (tile h.choose.1 (h.choose.2 + t • (h.choose.2 - (1 / 2, 0)))))) (Iic 0) 0
  else 0

/-- The line from a point of the tile to its middle. -/
theorem line_mem_unitTile {q : ℝ × ℝ} (hq : q ∈ unitTile) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    q + t • (q - (1 / 2, 0)) ∈ unitTile := by
  have h : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  have := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).add_smul_sub_mem hq h
    (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rwa [neg_smul, ← smul_neg, neg_sub] at this

theorem notMem_arcOuter_iff {q : ℝ × ℝ} (hq : q ∈ unitTile) (e : Bool) :
    (q.1, level e, q.2) ∉ arcOuter ↔ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hq
  have hb : ((q.1, level e, q.2) : ℝ × ℝ × ℝ) ∈ box :=
    ⟨⟨h₀, h₁⟩, RibbonGraph.level_mem e, h₂, h₃⟩
  simp only [arcOuter, mem_ofPred_eq, hb, true_and, not_or]
  constructor
  · rintro ⟨e₀, e₁, e₂, e₃⟩
    exact ⟨⟨lt_of_le_of_ne h₀ (Ne.symm e₀), lt_of_le_of_ne h₁ e₁⟩, lt_of_le_of_ne h₂ (Ne.symm e₂),
      lt_of_le_of_ne h₃ e₃⟩
  · rintro ⟨⟨e₀, e₁⟩, e₂, e₃⟩
    exact ⟨e₀.ne', e₁.ne, e₂.ne', e₃.ne⟩

namespace RibbonGraph

variable {Γ : RibbonGraph W} {i : S → W.W} {tip : ι → Fin Γ.arcs × Bool}

theorem tip_mem_box (a : Fin Γ.arcs × Bool) {q : ℝ × ℝ} (hq : q ∈ unitTile) :
    ((q.1, level a.2, q.2) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨hq.1, level_mem _, hq.2⟩

namespace IsTiled

variable (h : Γ.IsTiled i tile tip)

include h

/-- The tiles are not on coupons. -/
theorem arc_notMem (a : ι) {q : ℝ × ℝ} (hq : q ∈ unitTile) (c : Fin Γ.coupons) :
    Γ.arc (tip a).1 (q.1, level (tip a).2, q.2) ∉ Γ.coupon c '' box := by
  rintro ⟨p, hp, e⟩
  obtain ⟨k, top, hk, hl⟩ := Γ.arc_coupon _ c _ (tip_mem_box _ hq) p hp e.symm
  exact h.notMem_legs a c top (by rwa [← level_injective hl] at hk)

theorem continuousOn (a : ι) : ContinuousOn (i ∘ tile a) unitTile :=
  ((Γ.continuousOn_thick (.inl (tip a).1)).comp (f := fun q : ℝ × ℝ => (q.1, level (tip a).2, q.2))
    (by fun_prop) fun _ hq => tip_mem_box _ hq).congr (h.apply_tile a)

/-- Different tiles are disjoint. -/
theorem eq_of_tile_eq {a b : ι} {q q' : ℝ × ℝ} (hq : q ∈ unitTile) (hq' : q' ∈ unitTile)
    (e : tile a q = tile b q') : a = b ∧ q = q' := by
  have e := congrArg i e
  rw [h.apply_tile a q hq, h.apply_tile b q' hq'] at e
  have hr : (tip a).1 = (tip b).1 := by
    by_contra hr
    exact (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (tip_mem_box _ hq))
      (mem_image_of_mem _ (tip_mem_box _ hq')) e
  rw [hr] at e
  have e := Γ.injOn_thick (.inl (tip b).1) (tip_mem_box _ hq) (tip_mem_box _ hq') e
  simp only [Prod.mk.injEq] at e
  exact ⟨h.injective_tip (Prod.ext hr (level_injective e.2.1)), Prod.ext e.1 e.2.2⟩

theorem mem_body_iff (m : S) : i m ∈ Γ.body ↔ ∃ a, ∃ q ∈ unitTile, tile a q = m := by
  refine ⟨h.exists_tile_eq m, ?_⟩
  rintro ⟨a, q, hq, rfl⟩
  rw [h.apply_tile a q hq]
  exact Γ.mem_body_iff.2 (Or.inr ⟨_, mem_image_of_mem _ (tip_mem_box _ hq)⟩)

/-- The inner points of the thickened graph on the surface are the inner points of the tiles. -/
theorem mem_interior_iff (m : S) : i m ∈ interior Γ.body ↔
    ∃ a, ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, tile a q = m := by
  have key : ∀ a, ∀ q ∈ unitTile,
      i (tile a q) ∈ interior Γ.body ↔ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun a q hq => by
    rw [h.apply_tile a q hq, Γ.arc_mem_interior_iff _ (tip_mem_box _ hq) (h.arc_notMem a hq),
      notMem_arcOuter_iff hq]
  constructor
  · intro hm
    obtain ⟨a, q, hq, rfl⟩ := h.exists_tile_eq m (interior_subset hm)
    exact ⟨a, q, (key a q hq).1 hm, rfl⟩
  · rintro ⟨a, q, hq, rfl⟩
    exact (key a q (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq)).2 hq

/-- **The direction from the middle of a tile points out of the thickened graph**, in the charts of
every manifold into which the graph is mapped smoothly. -/
theorem pointsOut {j : W.W → V.W} (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hi : ∀ w, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)) (m : S) :
    PointsOut (extChartAt (𝓡∂ (2 + 1)) (j (i m)) ∘ j) Γ.body (i m) (tileVector (j ∘ i) tile m) := by
  by_cases hm : ∃ x : ι × ℝ × ℝ, x.2 ∈ unitTile ∧ tile x.1 x.2 = m
  · rw [tileVector, dif_pos hm]
    obtain ⟨hq, e⟩ := hm.choose_spec
    generalize hm.choose = x at hq e ⊢
    obtain ⟨a, q⟩ := x
    obtain rfl : tile a q = m := e
    obtain ⟨u, hu, hd⟩ := Γ.exists_pointsOut_arc hj hi (tip a).1 (tip_mem_box (tip a) hq)
      (h.arc_notMem a hq)
    rw [← h.apply_tile a q hq] at hu hd
    have hd' : HasDerivWithinAt (fun t : ℝ => extChartAt (𝓡∂ (2 + 1)) ((j ∘ i) (tile a q))
        ((j ∘ i) (tile a (q + t • (q - (1 / 2, 0)))))) u (Iic 0) 0 := by
      refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Iic
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with t ht ht'
      rw [Function.comp_apply, Function.comp_apply,
        h.apply_tile a _ (line_mem_unitTile hq ⟨le_of_lt ht', ht⟩)]
      simp
    rwa [hd'.derivWithin (uniqueDiffWithinAt_Iic 0)]
  · rw [tileVector, dif_neg hm]
    exact pointsOut_of_notMem Γ.isCompact_body.isClosed (fun hb => hm (by
      obtain ⟨a, q, hq, e⟩ := h.exists_tile_eq m hb
      exact ⟨(a, q), hq, e⟩)) 0

end IsTiled

end RibbonGraph

end FurtherTheory.GraphHQFT

end
