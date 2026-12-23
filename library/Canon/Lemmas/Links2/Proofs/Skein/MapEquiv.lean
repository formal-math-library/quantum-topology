import Canon.Lemmas.Links2.Proofs.Skein.InducedMap
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction

/-!
# Isomorphisms of skein algebras induced by diffeomorphisms of surfaces

An orientation-preserving diffeomorphism of surfaces induces an isomorphism of skein algebras.  The
comparison of the skein algebras of the proofs with the official ones carries the isomorphism of the
proofs to the official one.

## Main result

* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv_mapEquiv`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
  [SecondCountableTopology F']
  {o : Canon.ManifoldOrientation I F} {o' : Canon.ManifoldOrientation I' F'}
  (hF : Module.finrank ℝ E = 2) (hF' : Module.finrank ℝ E' = 2)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The isomorphisms induced by a diffeomorphism of surfaces agree**, for all oriented surfaces
with or without boundary and corners.  The proofs give the diffeomorphism as a smooth map `f` with a
smooth inverse `g`. -/
theorem kauffmanBracketEquiv_mapEquiv {f : F → F'} {g : F' → F} (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I' I ∞ g) (ho : Canon.IsOrientationPreserving o o' f)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (x : Canon.SkeinAlgebra o R A) :
    kauffmanBracketEquiv o' hF' R A (Canon.SkeinAlgebra.mapEquiv R A hf hg ho hgf hfg x) =
      Published2.SkeinAlgebra.mapEquiv ⟨⟨f, g, hgf, hfg⟩, hf, hg⟩ (preserves_ofOther ho) R A
        (kauffmanBracketEquiv o hF R A x) :=
  kauffmanBracketEquiv_inducedMap hF hF' R A hf (Function.LeftInverse.injective hgf) ho x

end Published2.Links.SkeinAlgebra
