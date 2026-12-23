import Canon.Combinatorics.Multigraph.TuttePolynomial
import Canon.Other.Proofs.Knot.Tangle.ArcDiagram
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The pieces of a drawing are the components of its graph

A drawing is given by its half edges, by the involution `arc` that joins them to edges, and by the
permutation `turn` that goes round the vertices.  `Canon.RegionTree.numPieces arc turn` counts its
connected pieces as the classes of half edges under both maps.  The drawing is also a graph in the
official sense: its vertices are the cycles of `turn` and its edges the pairs that `arc` joins.  The
pieces are the connected components of this graph.

## Main definitions

* `Published2.Links.Drawing.graph`: the graph of a drawing.

## Main results

* `Published2.Links.Drawing.numPieces_eq_numComponents`: the two numbers agree for every drawing.
-/

open Equiv.Perm Function Canon

namespace Published2.Links.Drawing

variable {H : Type}

/-- The vertices of a drawing: the cycles of the permutation that goes round them. -/
abbrev Vertex (turn : Equiv.Perm H) : Type :=
  Quotient (SameCycle.setoid turn)

/-- The vertex of a half edge. -/
abbrev vertex (turn : Equiv.Perm H) (x : H) : Vertex turn :=
  Quotient.mk _ x

/-- The graph of a drawing.  Its vertices are the cycles of `turn`, its edges the unordered pairs of
half edges that `arc` joins, and an edge leads from the vertex of one of its halves to the vertex of
the other. -/
def graph {arc : H → H} (harc : Involutive arc) (turn : Equiv.Perm H) :
    Graph (Vertex turn) (Sym2 H) where
  vertexSet := Set.univ
  IsLink e u v := ∃ x, e = s(x, arc x) ∧ u = vertex turn x ∧ v = vertex turn (arc x)
  isLink_symm := fun e _ => ⟨by
    rintro u v ⟨x, rfl, rfl, rfl⟩
    exact ⟨arc x, by rw [harc x, Sym2.eq_swap], rfl, by rw [harc x]⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v w t ⟨x, rfl, rfl, rfl⟩ ⟨y, h, rfl, rfl⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inl rfl, .inr rfl]
  left_mem_of_isLink := fun _ _ _ _ => trivial

variable {arc : H → H} (harc : Involutive arc) (turn : Equiv.Perm H)

/-- The vertices of two half edges are connected in the graph of a drawing exactly when the half
edges are equivalent under the two maps. -/
theorem reachable_graph_iff {x y : H} :
    (graph harc turn).Reachable (vertex turn x) (vertex turn y) ↔ generatedSetoid arc turn x y := by
  have hturn : ∀ a b : H, SameCycle turn a b → generatedSetoid arc turn a b := by
    rintro a b ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact .refl _
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, mul_apply]
      exact .trans _ _ _ ih (.rel _ _ (.inr rfl))
    | pred k ih =>
      refine .trans _ _ _ ih (.symm _ _ (.rel _ _ (.inr ?_)))
      rw [← mul_apply, ← zpow_one_add]
      congr 2
      ring
  constructor
  · rintro ⟨-, h⟩
    have key : ∀ v, Relation.ReflTransGen (graph harc turn).Adj (vertex turn x) v →
        ∀ y, vertex turn y = v → generatedSetoid arc turn x y := by
      intro v hv
      induction hv with
      | refl => exact fun y hy => hturn _ _ (Quotient.exact hy).symm
      | tail _ h ih =>
        obtain ⟨e, z, -, rfl, rfl⟩ := h
        exact fun y hy => .trans _ _ _ (.trans _ _ _ (ih z rfl) (.rel _ _ (.inl rfl)))
          (hturn _ _ (Quotient.exact hy).symm)
    exact key _ h y rfl
  · refine fun h => ⟨trivial, ?_⟩
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact .single ⟨_, a, rfl, rfl, rfl⟩
      · rw [show vertex turn (turn a) = vertex turn a from
          Quotient.sound (SameCycle.symm ⟨1, rfl⟩)]
    | refl => exact .refl
    | symm a b _ ih => exact Std.Symm.symm _ _ ih
    | trans a b c _ _ ih ih' => exact ih.trans ih'

variable [Fintype H] [DecidableEq H]

/-- **The connected pieces of a drawing are as many as the connected components of its graph**, for
every finite set of half edges, every involution that joins them to edges and every permutation that
goes round the vertices. -/
theorem numPieces_eq_numComponents :
    RegionTree.numPieces arc turn = (graph harc turn).numComponents := by
  have hker : Setoid.ker (fun x : H => {v | (graph harc turn).Reachable (vertex turn x) v}) =
      generatedSetoid arc turn := by
    ext x y
    rw [← reachable_graph_iff harc turn, Setoid.ker_def]
    constructor
    · exact fun h => (Set.ext_iff.1 h _).2 ⟨trivial, .refl⟩
    · exact fun h => Set.ext fun v =>
        ⟨fun hv => ⟨trivial, (Std.Symm.symm _ _ h.2 : Relation.ReflTransGen _ _ _).trans hv.2⟩,
          fun hv => ⟨trivial, h.2.trans hv.2⟩⟩
  rw [RegionTree.numPieces, numClassesUnder_eq_card_quotient harc.injective turn.injective, ← hker,
    Nat.card_congr (Setoid.quotientKerEquivRange _), Graph.numComponents, ← Nat.card_coe_set_eq]
  congr 2
  ext C
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨vertex turn x, trivial, rfl⟩
  · rintro ⟨v, -, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep v
    exact ⟨x, rfl⟩

end Published2.Links.Drawing
