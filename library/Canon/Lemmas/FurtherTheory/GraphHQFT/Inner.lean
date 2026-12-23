/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Filling

/-!
# Graphs in the interior of a manifold

A `G`-graph need not meet the boundary of its manifold.  Then the two surfaces of the boundary lie
off the graph.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.IsInner`: the graph lies in the interior.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.support_subset`: upright graphs do.
-/

open Set
open scoped Manifold

universe v

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- A graph none of whose arcs ends on the boundary lies in the interior. -/
theorem support_subset_interior (h : ∀ r e, ∃ c top, (r, e) ∈ Γ.legs c top) :
    Γ.support ⊆ (𝓡∂ (2 + 1)).interior W.W := by
  have hb : ∀ e : Γ.Stratum, ∀ p ∈ FieldTheoryResults.SurgeryHQFT.box,
      Γ.thick e p ∈ (𝓡∂ (2 + 1)).interior W.W := by
    intro e p hp
    obtain ⟨_, ⟨U, -, hU, -, -, H⟩, rfl⟩ : ∃ F, IsThick W F (Γ.thick e) ∧ F = ∅ := by
      cases e with
      | inl r =>
        refine ⟨_, Γ.isThick_arc r, eq_empty_of_forall_notMem fun b hb => ?_⟩
        obtain ⟨c, top, hc⟩ := h r b
        exact hb c top hc
      | inr c => exact ⟨_, Γ.isThick_coupon c, rfl⟩
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    obtain ⟨e, he, -⟩ := (H p ⟨hU hp, by simp [within]⟩).2.1.1 hb
    exact he
  rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy <;>
    obtain ⟨i, ⟨s, t, z⟩, hp, rfl⟩ := hy
  · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
    exact hb (.inr i) _ ⟨hs, ht, by norm_num⟩
  · obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    exact hb (.inl i) _ ⟨⟨by norm_num, by norm_num⟩, ht, by norm_num⟩

/-- An upright graph lies in the interior. -/
theorem IsUpright.support_subset (h : Γ.IsUpright) : Γ.support ⊆ (𝓡∂ (2 + 1)).interior W.W :=
  support_subset_interior fun r e => (h.1 r e).imp fun _ hc => ⟨_, hc⟩

end RibbonGraph

namespace GGraph

variable {X : Type v} [TopologicalSpace X] {x : X} {P : GGraph X x}

variable (P) in
/-- The graph lies in the interior of the manifold. -/
abbrev IsInner : Prop :=
  P.graph.support ⊆ (𝓡∂ (2 + 1)).interior P.space.W

theorem incl₀_mem (h : P.IsInner) (m : P.space.base₀.M) :
    P.space.incl₀ m ∈ P.graph.supportᶜ := fun hm =>
  disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := P.space.W)) (h hm)
    (P.space.range_union ▸ Or.inl (mem_range_self m))

theorem incl₁_mem (h : P.IsInner) (m : P.space.base₁.M) :
    P.space.incl₁ m ∈ P.graph.supportᶜ := fun hm =>
  disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := P.space.W)) (h hm)
    (P.space.range_union ▸ Or.inr (mem_range_self m))

end GGraph

end FurtherTheory.GraphHQFT
