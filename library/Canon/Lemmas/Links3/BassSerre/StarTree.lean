/-
The star on a set is a tree.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Stars

The star with one edge for every element of a set `α` has a centre, `none`, joined to the leaves,
the elements of `α`.  It is the complete bipartite graph `SimpleGraph.comap Option.isNone ⊤` on
`Option α`.

## Main results

* `Published3.BassSerre.isTree_star`: a star is a tree.
-/

namespace Published3.BassSerre

open SimpleGraph

variable {α : Type*}

/-- The edges of a star join its centre to the leaves. -/
theorem star_adj {a b : Option α} : (SimpleGraph.comap Option.isNone ⊤).Adj a b ↔
    ∃ x, a = none ∧ b = some x ∨ a = some x ∧ b = none := by
  cases a <;> cases b <;> simp

variable (α) in
/-- A star is a tree. -/
theorem isTree_star : (SimpleGraph.comap Option.isNone ⊤ : SimpleGraph (Option α)).IsTree := by
  have hc : ∀ a : Option α, (SimpleGraph.comap Option.isNone ⊤).Reachable none a := fun a => by
    cases a with
    | none => rfl
    | some x => exact (star_adj.2 ⟨x, .inl ⟨rfl, rfl⟩⟩).reachable
  refine ⟨⟨fun a b => (hc a).symm.trans (hc b)⟩, isAcyclic_iff_forall_adj_isBridge.2 ?_⟩
  suffices h : ∀ x : α, (SimpleGraph.comap Option.isNone ⊤).IsBridge s(some x, none) by
    intro a b hab
    obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := star_adj.1 hab
    · exact Sym2.eq_swap ▸ h x
    · exact h x
  intro x
  rw [isBridge_iff]
  rintro ⟨γ⟩
  cases γ with
  | cons h _ =>
    rw [deleteEdges_adj, star_adj] at h
    obtain ⟨⟨y, h' | h'⟩, h''⟩ := h
    · simp at h'
    · exact h'' (by simp [h'.2])

end Published3.BassSerre
