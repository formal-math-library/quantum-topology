/-
The labelled graphs of the tetrahedra of a complex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.GluedVertex
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedSum

/-!
# The labelled graphs of the tetrahedra of a complex

A colour and a tail for every edge of a complex give every tetrahedron a labelled graph: its
vertex `a` is the face opposite to the vertex `a`, and at a face the edges run along the boundary.
Across a face the two graphs are seen from opposite ends.

## Main definitions

* `SpineCalculus.TetComplex.IsCoherent`: labelled graphs that fit along the faces.
* `SpineCalculus.TetComplex.labelling`: the labelled graphs of a colour and a tail on every edge.

## Main results

* `SpineCalculus.TetComplex.isCoherent_labelling`.
-/

open CategoryTheory

universe u

namespace SpineCalculus

open PivotalCategoryB TuraevViro

namespace TetComplex

variable (K : TetComplex) {C : Type u}

/-- Labelled graphs of the tetrahedra fit along the faces when glued ends have one colour and are
seen from opposite sides. -/
def IsCoherent (L : K.Tet → TetrahedralLabelling C) : Prop :=
  ∀ (f : K.Face) (b : Fin 4) (h : (K.side (f, false)).2 ≠ b),
    (L (K.side (f, true)).1).edgeEnd (K.perm f (K.side (f, false)).2) (K.perm f b)
        ((K.perm f).injective.ne h) =
      flipEnd ((L (K.side (f, false)).1).edgeEnd (K.side (f, false)).2 b h)

/-- The higher end of an edge is one of its ends. -/
theorem topEnd_mem (rk : K.Vertex ↪ ℕ) (e : K.Edge) : K.topEnd rk e ∈ K.ends e := by
  obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
  have h := K.ends_edge t a b hab
  rcases le_total (rk (K.vertex t a)) (rk (K.vertex t b)) with hle | hle
  · rw [K.topEnd_eq rk h hle, h]
    exact Sym2.mem_mk_right _ _
  · rw [K.topEnd_eq rk (h.trans Sym2.eq_swap) hle, h]
    exact Sym2.mem_mk_left _ _

variable (tail : K.Edge → K.Vertex) (ht : ∀ e, tail e ∈ K.ends e)

open Classical in
include ht in
/-- Of the two ends of an edge exactly one is its tail. -/
theorem decide_eq_tail_swap {t : K.Tet} {x y : Fin 4} (h : x ≠ y) :
    decide (K.vertex t y = tail (K.edge t x y)) = !decide (K.vertex t x = tail (K.edge t x y)) := by
  have hm := ht (K.edge t x y)
  rw [K.ends_edge t x y h, Sym2.mem_iff] at hm
  have hne := (K.vertex_injective t).ne h
  rcases hm with hm | hm
  · simp [hm, hne.symm]
  · simp [hm, hne]

open Classical in
/-- The labelled graph of a tetrahedron: from `a` to `b` it has the colour of the edge `x, y` with
`a, b, x, y` even, running on when `x` is the tail. -/
noncomputable def labelling (c : K.Edge → C) (t : K.Tet) : TetrahedralLabelling C where
  edgeEnd a b _ :=
    (c (K.edge t (oppositeEdge a b).1 (oppositeEdge a b).2),
      decide (K.vertex t (oppositeEdge a b).1 =
        tail (K.edge t (oppositeEdge a b).1 (oppositeEdge a b).2)))
  edgeEnd_symm a b h := by
    have hs : oppositeEdge b a = ((oppositeEdge a b).2, (oppositeEdge a b).1) := by
      revert a b; decide
    simp only [hs]
    rw [K.edge_symm t (oppositeEdge a b).1 (oppositeEdge a b).2,
      K.decide_eq_tail_swap tail ht (oppositeEdge_ne a b h).2.2]

/-- The labelled graphs of a colour and a tail on every edge fit along the faces. -/
theorem isCoherent_labelling (c : K.Edge → C) : K.IsCoherent (K.labelling tail ht c) := by
  classical
  intro f b h
  have hopp := oppositeEdge_of_odd _ (K.sign_perm f) _ b h
  obtain ⟨hx, hy, hxy⟩ := oppositeEdge_ne _ b h
  simp only [labelling, flipEnd, hopp]
  rw [K.edge_perm f _ _ hxy.symm hy hx, K.edge_symm, K.vertex_perm f _ hy,
    K.decide_eq_tail_swap tail ht hxy]

end TetComplex

end SpineCalculus
