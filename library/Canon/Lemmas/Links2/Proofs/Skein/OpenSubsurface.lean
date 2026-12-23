import Canon.Lemmas.Skein.FiniteGeneration.Reduction
import Canon.Published2.SkeinAlgebraMap

/-!
# The skein algebra of an open part of a surface

The homomorphism of skein algebras that the proofs use for an open subset of a surface is the
official homomorphism of the inclusion.
-/

open TopologicalSpace
open scoped Manifold ContDiff

namespace Published2.Links.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- For every open subset `U` of an oriented surface `F` the homomorphism `inclOpens` of the proofs,
from the skein algebra of `U` to that of `F`, is the official homomorphism induced by the embedding
of `U` in `F`. -/
theorem inclOpens_eq_map (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (U : Opens F) : Skein.SkeinAlgebra.inclOpens o R A U = Published2.SkeinAlgebra.map
      contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves U) R A :=
  rfl

end Published2.Links.SkeinAlgebra
