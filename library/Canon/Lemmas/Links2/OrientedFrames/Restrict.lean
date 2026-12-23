/-
The inclusion of an open subset preserves the orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Published2.ManifoldOrientation.Induced

/-!
# The orientation of an open subset

The inclusion of an open subset, with the orientation that it inherits, preserves the orientation.
-/

open scoped Manifold

namespace Published2.ManifoldOrientation

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The inclusion of an open subset, with the orientation that it inherits, preserves the
orientation. -/
theorem preserves_restrict (o : Manifold.Orientation I M) (U : TopologicalSpace.Opens M) :
    (restrict o U).Preserves o (Subtype.val : U → M) :=
  Manifold.Orientation.preserves_comap o _ _ _

end Published2.ManifoldOrientation
