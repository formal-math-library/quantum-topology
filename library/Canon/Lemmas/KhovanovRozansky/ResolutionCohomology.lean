import Canon.Lemmas.KhovanovRozansky.ClosedGraphGrading
import Canon.Lemmas.KhovanovRozansky.ResolutionCircles

/-!
# The cohomology of the resolutions of a planar link diagram for `n = 2`

For `n = 2` the cohomology `H(Γ)` of every resolution `Γ` of a planar oriented link diagram is
isomorphic to the `k`-th tensor power of `ℚ[X]/(X²)`, where `k` is the number of circles left
when the wide edges of `Γ` are deleted.
-/

open scoped TensorProduct DirectSum

namespace KhovanovRozansky

/-- For `n = 2` the cohomology of a resolution of a planar oriented link diagram is isomorphic to
the `k`-th tensor power of `ℚ[X]/(X²)`, where `k` is the number of circles left when the wide
edges of the resolution are deleted. -/
theorem nonempty_cohomology_resolution_linearEquiv (D : Diagram.PD) (o : D.Orientation)
    (h : D.IsPlanar) (s : Fin D.numCrossings → Bool) :
    Nonempty ((⨁ j : ℤ, (resolution D o s).cohomology 2 j) ≃ₗ[ℚ]
      ⨂[ℚ]^((resolution D o s).numCirclesDeletingWideEdges)
          (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) :=
  (resolution D o s).nonempty_cohomology_linearEquiv rfl
    (wide_length_add_numCircles_resolution D o h s)

end KhovanovRozansky
