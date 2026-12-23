/-
Homomorphisms of graphs to trees that are injective near every vertex.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Homomorphisms of graphs to trees

`Published3.BassSerre.injective_of_locally_injective`: a homomorphism from a connected graph to an
acyclic graph is injective if it is injective on the neighbours of every vertex.
-/

namespace Published3.BassSerre

open SimpleGraph

variable {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}

theorem isChain_edges_map (f : X →g Y)
    (hf : ∀ {x y z}, X.Adj x y → X.Adj x z → f y = f z → y = z) {x y : V} (p : X.Walk x y)
    (h : p.edges.IsChain (· ≠ ·)) : (p.map f).edges.IsChain (· ≠ ·) := by
  induction p with
  | nil => exact .nil
  | cons hxy p ih =>
    cases p with
    | nil => exact .singleton _
    | cons hyz p =>
      rw [Walk.edges_cons, Walk.edges_cons, List.isChain_cons_cons] at h
      rw [Walk.map_cons, Walk.map_cons, Walk.edges_cons, Walk.edges_cons, List.isChain_cons_cons]
      refine ⟨fun h' => ?_, ih h.2⟩
      rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (f.map_adj hxy).ne h1
      · exact h.1 (by rw [hf hxy.symm hyz h1, Sym2.eq_swap])

/-- A homomorphism from a connected graph to an acyclic graph is injective if it is injective on the
neighbours of every vertex. -/
theorem injective_of_locally_injective (hX : X.Preconnected) (hY : Y.IsAcyclic) (f : X →g Y)
    (hf : ∀ {x y z}, X.Adj x y → X.Adj x z → f y = f z → y = z) : Function.Injective f := by
  intro x y hxy
  obtain ⟨p, hp⟩ := (hX x y).exists_isPath
  have h : (p.map f).IsPath := (hY.isPath_iff_isChain _).2
    (isChain_edges_map f hf p (List.Pairwise.isChain hp.isTrail.edges_nodup))
  have h' := h.nil_iff_eq.2 hxy
  rw [← Walk.length_eq_zero_iff, Walk.length_map, Walk.length_eq_zero_iff] at h'
  exact h'.eq

end Published3.BassSerre
