import Canon.QuantumHyperbolic.StateSum.Proofs.StellarWeights
import Canon.SimplicialComplex.Stellar

/-!
# Stellar subdivision of barycentric weights

Barycentric weights on a space have a simplicial complex beneath them. When the edge `{a, w}` of
the weights is cut at its midpoint `c`, the new simplices `Manifold3.Weights.stellarFaces` are those
of the official stellar subdivision of that complex on `{a, w}` with new vertex `c`.
-/

namespace Published3.Links.StellarWeights

variable {M N : Type*} [TopologicalSpace M]

/-- The simplicial complex of barycentric weights. -/
def complex (W : Manifold3.Weights M N) : PreAbstractSimplicialComplex N where
  faces := W.faces
  isRelLowerSet_faces s hs := ⟨W.nonempty s hs, fun t ht hne => W.mono s hs t ht hne⟩

/-- **Agreement.** The simplices of barycentric weights after their edge `{a, w}` is cut at `c` are
the faces of the official stellar subdivision of the complex of the weights on the simplex
`{a, w}` with new vertex `c`. -/
theorem faces_stellarSubdivisionB [DecidableEq N] (W : Manifold3.Weights M N) (a w c : N) :
    ((complex W).stellarSubdivisionB {a, w} c).faces = W.stellarFaces a w c :=
  rfl

/-- The complex of the subdivided weights is the official stellar subdivision. -/
theorem complex_stellar [DecidableEq N] (W : Manifold3.Weights M N) {a w c : N}
    (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w) (he : {a, w} ∈ W.faces) (hc : {c} ∉ W.faces) :
    complex (W.stellar haw hca hcw he hc) =
      (complex W).stellarSubdivisionB {a, w} c :=
  rfl

end Published3.Links.StellarWeights
