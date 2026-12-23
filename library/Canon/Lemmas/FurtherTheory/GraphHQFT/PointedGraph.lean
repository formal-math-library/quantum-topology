/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Colouring

/-!
# Every ribbon graph can be pointed

In every component that it meets a ribbon graph leaves points free, as those of its parallel copy.
So every ribbon graph in a compact oriented 3-manifold with pointed boundary is that of a `G`-graph.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_points`: the base points.
* `FurtherTheory.GraphHQFT.GGraph.surjective_graph`: the `G`-graphs.
-/

open Set FieldTheoryResults.SurgeryHQFT
open scoped Manifold

universe v

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- Every component that the graph meets has a point off the graph. -/
theorem exists_notMem_support {w : W.W} (hw : w ∈ Γ.support) :
    ∃ p ∉ Γ.support, p ∈ connectedComponent w := by
  have key : ∀ e, ∀ q ∈ box, Γ.thick e q = w → ∃ p ∉ Γ.support, p ∈ connectedComponent w := by
    rintro e q hq rfl
    have hb : IsPreconnected box := ((convex_Icc (0 : ℝ) 1).prod
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))).isPreconnected
    have hc : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ box := by norm_num [box]
    exact ⟨_, Γ.thick_notMem e hc one_ne_zero, (hb.image _
      (Γ.continuousOn_thick e)).subset_connectedComponent (mem_image_of_mem _ hq)
        (mem_image_of_mem _ hc)⟩
  rcases hw with hw | hw
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩ := mem_iUnion.1 hw
    exact key (.inr c) _ ⟨hs, ht, by norm_num⟩ h
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := mem_iUnion.1 hw
    exact key (.inl r) _ ⟨by norm_num, ht, by norm_num⟩ h

/-- **Every ribbon graph can be pointed**: there are base points off the graph, one in each closed
component of the manifold that meets the graph. -/
theorem exists_points : ∃ s : Set W.W,
    (∀ p ∈ s, p ∉ Γ.support ∧ Disjoint (connectedComponent p) ((𝓡∂ (2 + 1)).boundary W.W) ∧
      (connectedComponent p ∩ Γ.support).Nonempty) ∧
    ∀ w ∈ Γ.support, Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W) →
      ∃! p, p ∈ s ∧ p ∈ connectedComponent w := by
  let T : Set W.W := {w ∈ Γ.support | Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W)}
  have h (C : ConnectedComponents.mk '' T) : ∃ p : W.W, ConnectedComponents.mk p = C.1 ∧
      p ∉ Γ.support := by
    obtain ⟨_, w, hw, rfl⟩ := C
    obtain ⟨p, hp, hpw⟩ := Γ.exists_notMem_support hw.1
    exact ⟨p, ConnectedComponents.coe_eq_coe'.2 hpw, hp⟩
  choose p hp hp' using h
  refine ⟨range p, ?_, fun w hw hd => ?_⟩
  · rintro _ ⟨C, rfl⟩
    obtain ⟨w, hw, hC⟩ := C.2
    have e := ConnectedComponents.coe_eq_coe.1 ((hp C).trans hC.symm)
    exact ⟨hp' C, e ▸ hw.2, e ▸ ⟨w, mem_connectedComponent, hw.1⟩⟩
  · refine ⟨p ⟨_, mem_image_of_mem _ ⟨hw, hd⟩⟩, ⟨mem_range_self _,
      ConnectedComponents.coe_eq_coe'.1 (hp _)⟩, ?_⟩
    rintro _ ⟨⟨C, rfl⟩, hC⟩
    exact congrArg p (Subtype.ext ((hp C).symm.trans (ConnectedComponents.coe_eq_coe'.2 hC)))

end RibbonGraph

/-- **Every ribbon graph is that of a `G`-graph**, over any pointed space. -/
theorem GGraph.surjective_graph (X : Type v) [TopologicalSpace X] (x : X) :
    Function.Surjective fun P : GGraph X x =>
      (⟨P.space, P.graph⟩ : Σ W : HQFT.Cobordism.{0} 2, RibbonGraph W) := by
  rintro ⟨W, Γ⟩
  obtain ⟨s, hs, hs'⟩ := Γ.exists_points
  exact ⟨⟨W, Γ, s, hs, hs', .mk ⟨.const _ x, fun _ _ => rfl⟩⟩, rfl⟩

end FurtherTheory.GraphHQFT
