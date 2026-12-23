import Canon.Lemmas.Links2.Proofs.Skein.InducedMap
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components

/-!
# The skein algebra of an open part of a surface

The inclusion of an open subset in an oriented surface induces a homomorphism of skein algebras.
The version of the proofs, for links given by curves with vector fields, is the official
homomorphism `Published2.SkeinAlgebra.map` of the inclusion.

## Main results

* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv_mapOpens`
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (R : Type*) [CommRing R] (A : Rˣ) (U : Opens F)

/-- **The homomorphism of an open part of a surface**, for all oriented surfaces with or without
boundary and corners: the isomorphisms of the skein algebras of the proofs with the official ones
carry it to the official homomorphism of the inclusion. -/
theorem kauffmanBracketEquiv_mapOpens [SecondCountableTopology F]
    (o : Canon.ManifoldOrientation I F)
    (hF : Module.finrank ℝ E = 2) (x : Canon.SkeinAlgebra (o.restrict U) R A) :
    kauffmanBracketEquiv o hF R A (Canon.SkeinAlgebra.mapOpens o R A U x) =
      Published2.SkeinAlgebra.map contMDiff_subtype_val Subtype.val_injective
        (preserves_ofOther (Canon.ManifoldOrientation.isOrientationPreserving_restrict o U)) R A
        (kauffmanBracketEquiv (o.restrict U) hF R A x) :=
  kauffmanBracketEquiv_inducedMap hF hF R A contMDiff_subtype_val Subtype.val_injective
    (Canon.ManifoldOrientation.isOrientationPreserving_restrict o U) x

end Published2.Links.SkeinAlgebra
