import Canon.Lemmas.Links3.PolyhedralGluing.BoundaryVertex

/-!
# Simple boundary patterns and surfaces

* `Published3.PatternedGluing.ofEdges`: a boundary pattern without isolated vertices.
* `Published3.PatternedGluing.ofVertices`: a boundary pattern without edges.
* `Published3.PatternedGluing.ofGluing`: a gluing of polyhedra with the empty boundary pattern.
* `Published3.PatternedGluing.emptySurface`: the empty surface in a gluing of polyhedra.
* `Published3.PatternedGluing.vertexOf_apply_mem_iff`: isomorphisms that carry the edges of the
  patterns to each other do so with the vertices, when none of them are isolated.

This file contains lemmas and auxiliary definitions only.
-/

namespace Published3.PatternedGluing

open PolyhedralGluing

/-- A gluing of polyhedra with the boundary pattern that consists of the edges of the darts in `A`
and their ends. -/
abbrev ofEdges {D : Type*} [Finite D] (G : PolyhedralGluing D) (A : Set D)
    (flip_mem : ∀ d ∈ A, G.flip d ∈ A) (glue_mem : ∀ d ∈ A, G.glue d ∈ A)
    (isBoundaryEdge : ∀ d ∈ A, G.IsBoundaryEdge d) : PatternedGluing D where
  toPolyhedralGluing := G
  pattern := A
  patternVertices := G.vertexOf '' A
  flip_mem_pattern := flip_mem _
  glue_mem_pattern := glue_mem _
  isBoundaryEdge := isBoundaryEdge _
  vertexOf_mem := Set.mem_image_of_mem _
  exists_glue_eq := by
    rintro _ ⟨d, hd, rfl⟩
    exact (isBoundaryEdge d hd).exists_glue_eq

/-- A gluing of polyhedra with the boundary pattern that consists of the vertices in `V`. -/
abbrev ofVertices {D : Type*} [Finite D] (G : PolyhedralGluing D) (V : Set G.Vertex)
    (exists_glue_eq : ∀ v ∈ V, ∃ d, G.glue d = d ∧ G.vertexOf d = v) : PatternedGluing D where
  toPolyhedralGluing := G
  pattern := ∅
  patternVertices := V
  flip_mem_pattern h := h
  glue_mem_pattern h := h
  isBoundaryEdge h := h.elim
  vertexOf_mem h := h.elim
  exists_glue_eq := exists_glue_eq _

/-- A gluing of polyhedra with the empty boundary pattern. -/
abbrev ofGluing {D : Type*} [Finite D] (G : PolyhedralGluing D) : PatternedGluing D :=
  ofVertices G ∅ fun _ h => h.elim

/-- The empty surface. -/
def emptySurface {D : Type*} [Finite D] (G : PolyhedralGluing D) : G.Surface where
  count _ := 0
  arc := id
  count_flip _ := rfl
  count_glue _ := rfl
  arc_arc _ := rfl
  arc_ne p := p.2.elim0
  sameCycle_arc p := p.2.elim0
  passes_arc p := p.2.elim0
  arc_glue p := p.2.elim0

/-- When no vertices of the patterns are isolated, an isomorphism of gluings that carries the edges
of the patterns to each other does so with the vertices. -/
theorem vertexOf_apply_mem_iff {D D' : Type*} [Finite D] [Finite D'] {P : PatternedGluing D}
    {P' : PatternedGluing D'} (hP : P.patternVertices = P.vertexOf '' P.pattern)
    (hP' : P'.patternVertices = P'.vertexOf '' P'.pattern) {e : D ≃ D'}
    (hn : ∀ d, P'.next (e d) = e (P.next d)) (hf : ∀ d, P'.flip (e d) = e (P.flip d))
    (hg : ∀ d, P'.glue (e d) = e (P.glue d)) (hp : ∀ d, e d ∈ P'.pattern ↔ d ∈ P.pattern) (d : D) :
    P'.vertexOf (e d) ∈ P'.patternVertices ↔ P.vertexOf d ∈ P.patternVertices := by
  rw [hP, hP']
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨x, (hp x).1 hx, (vertexOf_apply_eq_iff hn hf hg).1 h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨e x, (hp x).2 hx, (vertexOf_apply_eq_iff hn hf hg).2 h⟩

end Published3.PatternedGluing
