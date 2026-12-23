import Canon.Lemmas.Links2.Proofs.TriangleSurface.Boundary
import Canon.Lemmas.Links2.Proofs.TriangleSurface.DualGraph

/-!
# The second copies of the notions for sets of triangles

Some proofs use copies, in the namespace `Port.TriangleSurface`, of the notions for finite sets of
triangles in `Canon.TriangleSurface`. They agree with the same official notions.

## Main results

* `Published2.Links.TriangleSurface.port_coboundary_eq_simplicialBoundaryMap`: the boundary map.
* `Published2.Links.TriangleSurface.port_adj_iff`,
  `Published2.Links.TriangleSurface.port_isConnected_iff`: the dual graph and its connectedness.
-/

open AbstractSimplicialComplex Published2.Pseudomanifold Published2.PureComplex

namespace Published2.Links.TriangleSurface

variable {α : Type*} {T : Finset (Finset α)}

/-- The mod 2 sum `Port.TriangleSurface.coboundary` at an edge of a function `R` of the triangles in
`T` is the coefficient of the edge in the boundary of the chain `∑ R(t) t` of triangles, for every
set `T` of triangles of a simplicial complex `K`. -/
theorem port_coboundary_eq_simplicialBoundaryMap [LinearOrder α] {K : AbstractSimplicialComplex α}
    (hT : ∀ t ∈ T, t ∈ K ∧ t.card = 3) (R : Finset α → ZMod 2) (e : K.Simplex 1) :
    Port.TriangleSurface.coboundary T R e.vertices =
      simplicialBoundaryMap K (ZMod 2) 1 (chain hT R) e :=
  coboundary_eq_simplicialBoundaryMap hT R e

variable [DecidableEq α]

/-- Two different triangles share an edge with the property `P`, in the sense of
`Port.TriangleSurface.Adj`, exactly when they are neighbours in the dual graph of the complex that
the triangles generate and their intersection has the property `P`. -/
theorem port_adj_iff (hT : ∀ t ∈ T, t.card = 3) (P : Finset α → Prop) {s t : facets (complex T) 2}
    (hst : s ≠ t) :
    Port.TriangleSurface.Adj T P s t ↔
      (dualGraph (complex T) 2).Adj s t ∧ P ((s : Finset α) ∩ t) :=
  adj_iff hT P hst

/-- A set of triangles is connected in the sense of `Port.TriangleSurface.IsConnected` exactly when
the complex that it generates is strongly connected. -/
theorem port_isConnected_iff (hT : ∀ t ∈ T, t.card = 3) :
    Port.TriangleSurface.IsConnected T ↔ IsStronglyConnected (complex T) 2 :=
  isConnected_iff hT

end Published2.Links.TriangleSurface
