/-
A graph with a height in which each vertex has at most one lower neighbour is acyclic.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Acyclicity from a height

If neighbours never have equal height and no vertex has two neighbours below it, a highest vertex
of a cycle would have two, so there is no cycle.

## Main results

* `FurtherTheory.isAcyclic_of_height`
-/

namespace FurtherTheory

/-- A graph is acyclic when it has a height that differs at neighbours and each vertex has at most
one neighbour below it. -/
theorem isAcyclic_of_height {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    (hne : ∀ u v, G.Adj u v → f u ≠ f v)
    (huniq : ∀ v u u', G.Adj v u → G.Adj v u' → f u < f v → f u' < f v → u = u') :
    G.IsAcyclic := by
  classical
  intro x c hc
  obtain ⟨v, hv, hmax⟩ := c.support.toFinset.exists_max_image f ⟨x, by simp⟩
  rw [List.mem_toFinset] at hv
  set d := c.rotate v hv with hd
  have hdc : d.IsCycle := hc.rotate hv
  have hlt : ∀ u ∈ d.support, G.Adj v u → f u < f v := fun u hu hadj =>
    lt_of_le_of_ne
      (hmax u (List.mem_toFinset.2
        (by simpa [hd, SimpleGraph.Walk.mem_support_rotate_iff] using hu)))
      fun h => hne v u hadj h.symm
  have h1 := d.adj_snd hdc.not_nil
  have h2 := (d.adj_penultimate hdc.not_nil).symm
  exact hdc.snd_ne_penultimate (huniq v _ _ h1 h2 (hlt _ (d.getVert_mem_support 1) h1)
    (hlt _ (d.getVert_mem_support _) h2))

end FurtherTheory
