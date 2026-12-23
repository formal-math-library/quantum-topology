/-
The degree of the connected diagrams on lines and the official degree.
-/
import Canon.Lemmas.Jacobi.Strands.Holonomy
import Canon.Topology.Knot.FiniteType.JacobiDiagram.DiagramDegree

/-!
# The degree of connected diagrams on lines

The proofs work with connected diagrams on `n` lines whose vertices are numbered,
`Jacobi.Strands.Piece n`.  The official diagrams on a 1-manifold are the `UniTrivalentGraph`s.
A numbered diagram is such a graph on the disjoint union of `n` lines, and its degree
`Jacobi.Strands.Piece.degree` is the official degree `UniTrivalentGraph.jacobiDiagramDegree` of
this graph.

## Main statements

* `Published2.Links.PieceDegree.toGraph`: the graph on `n` lines of a numbered diagram.
* `Published2.Links.PieceDegree.degree_eq`: both degrees agree.
* `Published2.Links.PieceDegree.jacobiDiagramDegree_eq`: the official degree of any graph with the
  same half-edges and the same vertices is the degree of the numbered diagram.
-/

namespace Published2.Links.PieceDegree

open Jacobi Jacobi.Strands

variable {n : ℕ} {α V L : Type*}

/-- The vertices of a graph that has the half-edges of a diagram, with the same cyclic orders, are
the trivalent vertices and the legs of this diagram. -/
theorem card_vertices [Fintype V] [Fintype L] (G : UniTrivalentGraph α)
    (e : G.HalfEdge ≃ HalfEdge V L)
    (he : ∀ h, e (G.rot h) = Sum.map (fun p => (p.1, p.2 + 1)) id (e h)) :
    G.vertices.card = Fintype.card V + Fintype.card L := by
  classical
  let f : V ⊕ L → Finset G.HalfEdge :=
    Sum.elim (fun v => Finset.univ.image fun i : Fin 3 => e.symm (.inl (v, i)))
      fun l => {e.symm (.inr l)}
  have hf (h : G.HalfEdge) : ({h, G.rot h, G.rot (G.rot h)} : Finset _) =
      f (Sum.map Prod.fst id (e h)) := by
    obtain ⟨x, rfl⟩ := e.symm.surjective h
    have hr (y) : G.rot (e.symm y) = e.symm (Sum.map (fun p => (p.1, p.2 + 1)) id y) := by
      rw [Equiv.eq_symm_apply, he, Equiv.apply_symm_apply]
    rcases x with ⟨v, i⟩ | l
    · have hi : ∀ i : Fin 3, Finset.univ = {i, i + 1, i + 1 + 1} := by decide
      simp [f, hr, hi i, Finset.image_insert]
    · simp [f, hr]
  have hinj : Function.Injective f := by
    have hmem (x : HalfEdge V L) (p : V ⊕ L) (h : e.symm x ∈ f p) : Sum.map Prod.fst id x = p := by
      rcases p with v | l
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        rw [← e.symm.injective hi]
        rfl
      · rw [e.symm.injective (Finset.mem_singleton.1 h)]
        rfl
    rintro (v | l) q hq
    · exact hmem (.inl (v, 0)) q (hq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact hmem (.inr l) q (hq ▸ Finset.mem_singleton_self _)
  have : G.vertices = Finset.univ.image f := by
    ext s
    simp only [UniTrivalentGraph.vertices, Finset.mem_image, Finset.mem_univ, true_and, hf]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨v | l, rfl⟩
      · exact ⟨e.symm (.inl (v, 0)), by simp⟩
      · exact ⟨e.symm (.inr l), by simp⟩
  rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum]

/-- The official degree of a graph that has the half-edges of a numbered diagram, with the same
cyclic orders at the vertices, is the degree of this diagram. -/
theorem jacobiDiagramDegree_eq (P : Piece n) (G : UniTrivalentGraph α)
    (e : G.HalfEdge ≃ HalfEdge (Fin P.t) (Fin (P.s + 1)))
    (he : ∀ h, e (G.rot h) = Sum.map (fun p => (p.1, p.2 + 1)) id (e h)) :
    G.jacobiDiagramDegree = P.degree := by
  rw [UniTrivalentGraph.jacobiDiagramDegree, card_vertices G e he, Fintype.card_fin,
    Fintype.card_fin, Piece.degree]

/-- The graph of a numbered diagram on `n` lines: the half-edges, the edges and the cyclic orders
are those of the diagram, and the leg with the number `l` ends at the height `l` of its line. -/
@[simps]
def toGraph (P : Piece n) : UniTrivalentGraph (Fin n × ℝ) where
  HalfEdge := HalfEdge (Fin P.t) (Fin (P.s + 1))
  pair := P.graph.pair
  pair_pair := P.graph.pair_pair
  pair_ne := P.graph.pair_ne
  rot := Sum.map (fun p => (p.1, p.2 + 1)) id
  rot_rot_rot := by
    rintro (⟨v, i⟩ | l)
    · simp [add_assoc]
    · rfl
  foot := Sum.elim (fun _ => none) fun l => some (P.col l, (l : ℕ))
  rot_eq_of_foot := by
    rintro (p | l) a h
    · simp at h
    · rfl
  foot_injective := by
    rintro (p | l) (q | m) a h h'
    · simp at h
    · simp at h
    · simp at h'
    · have := (Prod.ext_iff.1 (Option.some_injective _ (h.trans h'.symm))).2
      exact congrArg _ (Fin.ext (Nat.cast_injective this))

/-- **The degree of a numbered connected diagram on `n` lines is its official degree**, that of its
graph on the disjoint union of the lines. -/
theorem degree_eq (P : Piece n) : P.degree = (toGraph P).jacobiDiagramDegree :=
  (jacobiDiagramDegree_eq P (toGraph P) (.refl _) fun _ => rfl).symm

end Published2.Links.PieceDegree
