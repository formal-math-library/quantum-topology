/-
The invariants of the torus-knot branes as sums over graphs of products of Hodge integrals.
-/
import Canon.AlgebraicGeometry.GromovWitten.Localization
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane

/-!
# Graph sums for the torus-knot branes

The integral over a fixed locus is a product over the vertices and edges of its graph: a vertex gives
the Hodge integral `GromovWitten.markedVertexContribution` and an edge `GromovWitten.edgeContribution`.

## Main definitions

* `GromovWitten.TorusKnotBrane.FixedGraph.weight`: the product of a graph.
* `GromovWitten.TorusKnotBrane.closedGraphSum`: the sum over the graphs, with insertions
  `[p₀] / (z - ψ)`.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Finset

variable {g d n a b e : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The vertex at the fixed point `α`, for the tangent weights `w` at the fixed points, the flags
numbered in any order. -/
def flagVertex (w : Fin 2 → Fin 3 → K) (α : Fin 2) (h : ℕ) {ι : Type} [Fintype ι] (z : ι → K)
    (c : Multiset ℕ := 0) : K :=
  markedVertexContribution h (w α) (fun f => z ((Fintype.equivFin ι).symm f)) c

/-- The product of a graph for the tangent weights `w` at the fixed points, with insertions
`[p₀] / (z_j - ψ)` and, at each vertex, markings with powers `c` of their cotangent classes: the
edge of degree `k` has flags `w 0 0 / k` at `p₀` and `w 1 0 / k` at `p₁`. -/
def FixedGraph.weight (w : Fin 2 → Fin 3 → K) (z : Fin n → K) (Γ : FixedGraph g d n a b e)
    (c : Fin a ⊕ Fin b → Multiset ℕ := 0) : K :=
  (∏ i, edgeContribution (w 0 0) (w 0 1) (w 0 2) (-1) (-1) (Γ.degree i)) *
    (∏ v, flagVertex w 0 (Γ.genus (Sum.inl v))
      (Sum.elim (fun j : {j // Γ.leg j = v} => z j)
        fun i : {i // (Γ.ends i).1 = v} => w 0 0 / (Γ.degree i : ℕ))
      (c (Sum.inl v))) *
    ∏ v, flagVertex w 1 (Γ.genus (Sum.inr v))
      (fun i : {i // (Γ.ends i).2 = v} => w 1 0 / (Γ.degree i : ℕ))
      (c (Sum.inr v))

/-- The product of a graph with marked points, each with its class and a power of `ψ`, summed over
the vertices on which they may lie.  A marked point multiplies its vertex by the restriction of its
class. -/
def FixedGraph.markedWeight (w : Fin 2 → Fin 3 → K) (z : Fin n → K) (γ : List (ℕ × (Fin 2 → K)))
    (Γ : FixedGraph g d n a b e) : K :=
  ∑ mark : Fin γ.length → Fin a ⊕ Fin b,
    Γ.weight w z (fun u => ((univ.filter fun i => mark i = u).val.map fun i => (γ.get i).1)) *
      ∏ i, (γ.get i).2 (vertexPlace (mark i))

/-- The sum over the graphs for the descendants `γ`, at the equivariant parameter `v`, with the
insertions `[p₀] / (z_j - ψ_j)`. -/
def closedGraphSum (P Q g d : ℕ) (v : K) (γ : List (ℕ × (Fin 2 → K))) (n : ℕ := 0)
    (z : Fin n → K := fun _ => 0) : K :=
  sumFixedGraph g d n fun Γ => Γ.markedWeight (fun α i => tangentWeights P Q α i • v) z γ

end GromovWitten.TorusKnotBrane
