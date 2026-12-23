/-
Plane diagrams in one piece are the connected diagrams.
-/
import Canon.Diagram.PlaneConnected
import Canon.Lemmas.Diagram.MeetsConnected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Diagrams in one piece

The proofs say that a plane diagram is in one piece if any two of its components are joined by a
chain of components, each meeting the next.  For diagrams with at least one component this is the
official connectedness: the union of the curves is a connected subset of the plane.  The empty
diagram is in one piece, and it is not connected.

## Main results

* `Published2.Links.Diagram.isConnected_iff_meetsConnected`
-/

open Set

namespace Published2.Links.Diagram

open _root_.Diagram

variable {n : ℕ}

/-- A plane diagram is connected in the official sense exactly when it has a component and any two
of its components are joined by a chain of components, each meeting the next. -/
theorem isConnected_iff_meetsConnected (D : PlaneDiagram n) :
    D.IsConnected ↔ n ≠ 0 ∧ D.MeetsConnected := by
  have hK (i : Fin n) : IsCompact (range (D i)) :=
    (D.periodic' i).compact_of_continuous Real.two_pi_pos.ne' (D.contDiff' i).continuous
  have hmeet (i j : Fin n) : D.Meets i j ↔ (range (D i) ∩ range (D j)).Nonempty :=
    ⟨fun ⟨s, t, h⟩ => ⟨D i s, ⟨s, rfl⟩, t, h.symm⟩,
      fun ⟨_, ⟨s, hs⟩, t, ht⟩ => ⟨s, t, hs.trans ht.symm⟩⟩
  constructor
  · intro h
    refine ⟨?_, fun i j => ?_⟩
    · rintro rfl
      obtain ⟨_, hx⟩ := h.nonempty
      obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact i.elim0
    · by_contra hij
      let S : Set (Fin n) := {k | Relation.ReflTransGen D.Meets i k}
      have hclosed (T : Set (Fin n)) : IsClosed (⋃ k ∈ T, range (D k)) :=
        T.toFinite.isClosed_biUnion fun k _ => (hK k).isClosed
      obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 h.isPreconnected
        (⋃ k ∈ S, range (D k)) (⋃ k ∈ Sᶜ, range (D k)) (hclosed S) (hclosed Sᶜ)
        (iUnion_subset fun k => by
          by_cases hk : k ∈ S
          · exact (subset_biUnion_of_mem (u := fun k => range (D k)) hk).trans subset_union_left
          · exact (subset_biUnion_of_mem (u := fun k => range (D k)) (show k ∈ Sᶜ from hk)).trans
              subset_union_right)
        ⟨D i 0, mem_iUnion.2 ⟨i, 0, rfl⟩, mem_biUnion (show i ∈ S from .refl) ⟨0, rfl⟩⟩
        ⟨D j 0, mem_iUnion.2 ⟨j, 0, rfl⟩, mem_biUnion (show j ∈ Sᶜ from hij) ⟨0, rfl⟩⟩
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
      exact hl (Relation.ReflTransGen.tail hk ((hmeet k l).2 ⟨x, hxk, hxl⟩))
  · rintro ⟨hn, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    refine IsConnected.iUnion_of_reflTransGen
      (fun i => isConnected_range (D.contDiff' i).continuous) fun i j => ?_
    exact Relation.ReflTransGen.mono (fun a b hab => (hmeet a b).1 hab) _ _ (h i j)

end Published2.Links.Diagram
