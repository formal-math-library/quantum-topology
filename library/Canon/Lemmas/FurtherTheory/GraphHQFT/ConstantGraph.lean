/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Filling
import Canon.Lemmas.FurtherTheory.GraphHQFT.RoundLoop

/-!
# Graphs in the sphere with the constant map

A ribbon graph in space, below a viewer, with the constant map from its complement.

## Main definitions

* `FurtherTheory.GraphHQFT.constantGraph`: the `G`-graph.
-/

open DefectTQFT Set FieldTheoryResults.SurgeryHQFT

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {Γ : RibbonGraph sphereBare.toCobordism}
  (h : ∀ e, ∀ q ∈ box, ∃ p : EuclideanSpace ℝ (Fin 3), p 2 < 1 ∧ Γ.thick e q = spaceSphere p)
  {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 ≤ v 2)

include h in
/-- A point above the graph is off it. -/
theorem spaceSphere_notMem_support (hv : 1 ≤ v 2) : spaceSphere v ∈ Γ.supportᶜ := by
  have key : ∀ e, ∀ q ∈ box, Γ.thick e q ≠ spaceSphere v := fun e q hq h' => by
    obtain ⟨p, hp, e'⟩ := h e q hq
    obtain rfl := spaceSphere_injective (e'.symm.trans h')
    exact hp.not_ge hv
  rintro (h' | h')
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h'⟩ := mem_iUnion.1 h'
    exact key (.inr c) _ ⟨hs, ht, by norm_num⟩ h'
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h'⟩ := mem_iUnion.1 h'
    exact key (.inl r) _ ⟨by norm_num, ht, by norm_num⟩ h'

/-- The graph with the constant map, seen by the viewer. -/
def constantGraph {X : Type v'} [TopologicalSpace X] (x : X) (hΓ : Γ.support.Nonempty) :
    GGraph X x where
  space := sphereBare.toCobordism
  graph := Γ
  points := {spaceSphere v}
  point_mem := by
    rintro _ rfl
    obtain ⟨y, hy⟩ := hΓ
    exact ⟨spaceSphere_notMem_support h hv, roundLoop.boundary_eq_empty ▸ disjoint_empty _,
      y, (roundLoop.connectedComponent_eq_univ _).ge (mem_univ _), hy⟩
  existsUnique_point w _ _ := by
    rw [roundLoop.connectedComponent_eq_univ]
    exact ⟨_, ⟨rfl, mem_univ _⟩, fun _ h => h.1⟩
  mapClass := .mk ⟨.const _ x, fun _ _ => rfl⟩

end FurtherTheory.GraphHQFT

end
