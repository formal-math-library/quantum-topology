/-
The vertices of the principal graph and the system of vertices used for the embedding theorem.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices

/-!
# The system of vertices of the principal graph

The vertices of the principal graph of a subfactor planar algebra are the elements of
`ShadedPlanar.Operations.GraphVertex`, and `ShadedPlanar.Operations.GraphVertex.rep` chooses a
projection in each of them.  The proof of the embedding theorem reads the same data in its
calculus of boxes, as the system of vertices `PlanarEmbedding.graphVertexSystem`.

Both have the same vertices and, under the bijection `PlanarEmbedding.boxEquiv` between the planar
algebra and the boxes, the same projections; this determines the system.  A minimal projection lies
in a vertex exactly when its box is equivalent to the projection which the system attaches to that
vertex, and the numbers of edges and the weights of the principal graph are those of the system.

## Main results

* `Published.Links.GraphVertexSystem.eq_graphVertexSystem_iff`: the representatives determine the
  system.
* `Published.Links.GraphVertexSystem.projEquiv_rep_iff`: the members of a vertex.
* `Published.Links.GraphVertexSystem.adj_eq` and `vertexDim_eq`: the edges and the weights.
-/

namespace Published.Links.GraphVertexSystem

open PlanarEmbedding ShadedPlanar SubfactorCalculus

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ)

/-- `PlanarEmbedding.graphVertexSystem` attaches to every vertex the box of its representative
`ShadedPlanar.Operations.GraphVertex.rep`. -/
theorem rep_eq (v : O.GraphVertex) :
    (graphVertexSystem h).rep v.1 v.2 = boxEquiv h v.1 (Operations.GraphVertex.rep v) :=
  graphVertexSystem_rep h v

/-- `PlanarEmbedding.graphVertexSystem` is the only system of vertices which attaches to every
element of `ShadedPlanar.Operations.GraphVertex` the box of its representative
`ShadedPlanar.Operations.GraphVertex.rep`. -/
theorem eq_graphVertexSystem_iff (S : VertexSystem (subfactorCalculus h) fun n => O.Vertex n) :
    S = graphVertexSystem h ↔
      ∀ v : O.GraphVertex, S.rep v.1 v.2 = boxEquiv h v.1 (Operations.GraphVertex.rep v) := by
  refine ⟨fun e v => e ▸ rep_eq h v, fun hS => ?_⟩
  obtain ⟨r, _, _, _, _⟩ := S
  obtain rfl : r = (graphVertexSystem h).rep := funext fun n => funext fun a => hS ⟨n, a⟩
  rfl

/-- The box of a minimal projection outside the ideal is equivalent to the projection which
`PlanarEmbedding.graphVertexSystem` attaches to a vertex if and only if this vertex of
`ShadedPlanar.Operations.GraphVertex` is the class of the projection. -/
theorem projEquiv_rep_iff {n : ℕ} (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) (a : O.Vertex n) :
    ProjEquiv (boxEquiv h n p) ((graphVertexSystem h).rep n a) ↔
      O.vertexMk p hp = (⟨n, a⟩ : O.GraphVertex) := by
  have hr : ProjEquiv (boxEquiv h n p) ((graphVertexSystem h).rep n (O.vertexMk p hp).2) :=
    (mvNEquiv_iff h _ _).1 (mvNEquiv_rep h p hp)
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have hab := (graphVertexSystem h).inj n _ a
      (hr.symm.trans ((graphVertexSystem h).minimal n _).1.isIdempotentElem
        ((graphVertexSystem h).minimal n a).1.isIdempotentElem e)
    exact congrArg (Sigma.mk n) hab
  · obtain rfl : (O.vertexMk p hp).2 = a := eq_of_heq (Sigma.mk.inj_iff.1 e).2
    exact hr

/-- The edges of the principal graph are those of `PlanarEmbedding.graphVertexSystem`. -/
theorem adj_eq (v w : O.GraphVertex) :
    O.depthGraph.adj v w =
      (graphVertexSystem h).upCount v w + (graphVertexSystem h).upCount w v :=
  adj_eq_upCount (graphVertexSystem h) (graphVertexSystem_rep h) v w

/-- The weights of the principal graph are those of `PlanarEmbedding.graphVertexSystem`. -/
theorem vertexDim_eq (v : O.GraphVertex) : O.vertexDim v = (graphVertexSystem h).lam v :=
  vertexDim_eq_lam (graphVertexSystem h) (graphVertexSystem_rep h) v

end Published.Links.GraphVertexSystem
