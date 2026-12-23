/-
The cells of finitely many affine functions and the complex of their chains: the notions of the
proofs about manifolds and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Arrangement.PortComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.SignComplex

/-!
# The complex of the sign cells

The proofs about piecewise linear manifolds triangulate a union of closed cells of finitely many
continuous affine functions by the chains of its cells, each represented by the mean of its
vertices. The notions agree with those of the official derived subdivision.

## Main results

* `Published2.Links.Arrangement.isSignClosed_iff_isSubcomplex`: unions of closed cells.
* `Published2.Links.Arrangement.signVertices_eq_vertices`: the vertices of a closed cell.
* `Published2.Links.Arrangement.isCellChain_iff`: chains of cells.
* `Published2.Links.Arrangement.signComplex_eq_derivedSubdivision`: the complex of the chains.
-/

namespace Published2.Links.Arrangement

open Published2.Arrangement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Finset (E →ᴬ[ℝ] ℝ)} {U : Set E}

/-- A set is closed for the cells of finitely many continuous affine functions exactly when it is a
subcomplex of their cell decomposition. -/
theorem isSignClosed_iff_isSubcomplex : Canon.IsSignClosed L U ↔ IsSubcomplex (functions L) U :=
  isSignClosed_iff L U

/-- The vertices of the closed cell of a point are the official ones. -/
theorem signVertices_eq_vertices (x : E) : Canon.signVertices L x = vertices (functions L) x :=
  signVertices_eq L x

/-- The complex of the chains of cells in a bounded union `U` of closed cells is the derived
subdivision of `U`, where the point chosen in each cell is the mean of its vertices. -/
theorem signComplex_eq_derivedSubdivision (hU : Canon.IsSignClosed L U)
    (hb : Bornology.IsBounded U) :
    Canon.signComplex L U = derivedSubdivision (functions L) U (centre L) fun x hx => by
      rw [centre_signVector]; exact hU.signVector_cellCentre hb hx :=
  signComplex_eq hU hb

/-- The sets of centres of incident cells in a bounded union `U` of closed cells represent the
chains of cells in `U`, where the point chosen in each cell is the mean of its vertices. -/
theorem isCellChain_iff (hU : Canon.IsSignClosed L U) (hb : Bornology.IsBounded U) {s : Finset E} :
    Canon.IsCellChain L U s ↔ Published2.Arrangement.IsCellChain (functions L) U (centre L) s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [Canon.IsCellChain, Published2.Arrangement.IsCellChain]
  · have h := congrArg (s ∈ ·.faces) (signComplex_eq_derivedSubdivision hU hb)
    exact (and_iff_right hs).symm.trans (h.to_iff.trans (and_iff_right hs))

end Published2.Links.Arrangement
