/-
The boundary of a boundary in a closed surface glued from triangles.
-/
import Canon.Published2.TriangleGluing.EdgeBoundary

/-!
# The boundary of a boundary

* `endCount_edgeAt`: the ends of the edge at a side.
* `edgeBoundary_apply`: the boundary of a chain of edges as a finite sum.
* `edgeBoundary_boundary`: the boundary of the boundary of a chain of triangles is zero.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} (g : TriangleGluing τ)

/-- The edge at a side has the ends of the side. -/
theorem endCount_edgeAt [DecidableEq g.Vertex] (v : g.Vertex) (s : τ × Fin 3) :
    g.endCount v (g.edgeAt s) = (if g.vertexAt (s.1, s.2 + 1) = v then 1 else 0) +
      if g.vertexAt (s.1, s.2 + 2) = v then 1 else 0 := by
  unfold endCount edgeAt
  rw [Quotient.lift_mk]
  congr

/-- The value of the boundary of a chain of edges at a vertex is a finite sum over the edges. -/
theorem edgeBoundary_apply [Finite τ] [Fintype g.Edge] (c : g.Edge → ZMod 2) (v : g.Vertex) :
    g.edgeBoundary c v = ∑ e, c e * g.endCount v e :=
  finsum_eq_sum_of_fintype _

/-- **The boundary of a boundary is zero**: the boundary of a chain of triangles has an even number
of ends at every vertex. -/
theorem edgeBoundary_boundary [Finite τ] (z : τ → ZMod 2) : g.edgeBoundary (g.boundary z) = 0 := by
  classical
  have := Fintype.ofFinite τ
  have := g.finite_edge
  have := Fintype.ofFinite g.Edge
  funext v
  let f : τ × Fin 3 → ZMod 2 := fun s => (if g.vertexAt (s.1, s.2 + 1) = v then 1 else 0) +
    if g.vertexAt (s.1, s.2 + 2) = v then 1 else 0
  have h0 : ∀ s, g.endCount v (g.edgeAt s) = f s := g.endCount_edgeAt v
  rw [edgeBoundary_apply, g.sum_edge (fun s => z s.1 * f s) _ fun s => ?_, Fintype.sum_prod_type]
  · refine Finset.sum_eq_zero fun t _ => ?_
    have h : ∀ b : Fin 3, ∑ a, (if g.vertexAt (t, a + b) = v then (1 : ZMod 2) else 0) =
        ∑ a, if g.vertexAt (t, a) = v then 1 else 0 := fun b =>
      Equiv.sum_comp (Equiv.addRight b) fun a => if g.vertexAt (t, a) = v then (1 : ZMod 2) else 0
    change ∑ i, z t * ((if g.vertexAt (t, i + 1) = v then 1 else 0) +
      if g.vertexAt (t, i + 2) = v then 1 else 0) = 0
    rw [← Finset.mul_sum, Finset.sum_add_distrib, h, h, CharTwo.add_self_eq_zero, mul_zero]
  · have h1 : f (g.partner s) = f s := by
      rw [← h0, ← h0, (g.edgeAt_eq_iff s (g.partner s)).2 (.inr rfl)]
    rw [h0, h1]
    exact add_mul _ _ _

end Published2.TriangleGluing
