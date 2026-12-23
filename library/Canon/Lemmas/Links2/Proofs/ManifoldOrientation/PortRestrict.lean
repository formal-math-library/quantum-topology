/-
The orientation of an open subset in the sense of positive frames.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Port
import Canon.Published2.ManifoldOrientation.Induced

/-!
# The orientation of an open subset

## Main result

* `Published2.Links.PortOrientation.equiv_restrict`: the orientation that an open subset inherits is
  the official one.
-/

open scoped Manifold

namespace Published2.Links.PortOrientation

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The official orientation that an open subset inherits from an oriented manifold becomes
`Port.ManifoldOrientation.restrict`, for all manifolds with corners. -/
theorem equiv_restrict (o : Manifold.Orientation I M) (U : TopologicalSpace.Opens M) :
    equiv I U (Published2.ManifoldOrientation.restrict o U) = (equiv I M o).restrict U :=
  equiv_comap o _ _ _

end Published2.Links.PortOrientation
