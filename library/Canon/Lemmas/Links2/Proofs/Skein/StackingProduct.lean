import Canon.Lemmas.Links2.Proofs.Skein.AlgebraWithBoundary
import Canon.Skein.KauffmanBracketSkeinAlgebra

/-!
# The skein algebra of a surface and its product

The skein algebra of an oriented surface `F` is built from closed curves with vector fields in
`F × (0, 1)` in the proofs, and from annuli in `F × ℝ` in the official version.  For every oriented
surface, with or without boundary, the two are isomorphic algebras, and the isomorphism carries the
stacking product of the one to that of the other.

## Main results

* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv`: the isomorphism.
* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv_mk`: its values at framed links.
* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv_mulHom`: the products agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] (o : Canon.ManifoldOrientation I F) (hF : Module.finrank ℝ E = 2)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The Kauffman bracket skein algebras** of an oriented surface are isomorphic, for every ring of
coefficients and every value of the parameter. -/
def kauffmanBracketEquiv : Canon.SkeinAlgebra o R A ≃ₐ[R]
    Skein.KauffmanBracketSkeinAlgebra (Manifold.Orientation.ofOther o) R A :=
  SkeinBoundary.algebraEquiv (Manifold.Orientation.ofOther o) hF R A

/-- The isomorphism sends the class of a framed link in the interior to the class of its thickening
along its vector fields. -/
theorem kauffmanBracketEquiv_mk {K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    (hK : Skein.OtherBridge.IsInterior K) {U : Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)}
    (h : Skein.OtherBridge.thickeningClass K = Quotient.mk _ U) :
    kauffmanBracketEquiv o hF R A (Canon.SkeinAlgebra.mk o R A K) =
      Skein.KauffmanBracketSkeinAlgebra.mk (Manifold.Orientation.ofOther o) R A U :=
  SkeinBoundary.algebraEquiv_mk (Manifold.Orientation.ofOther o) hF R A hK h

/-- **The stacking products agree**: the isomorphism of the skein algebras carries the bilinear map
that puts one framed link above another to the official one. -/
theorem kauffmanBracketEquiv_mulHom (x y : Canon.SkeinAlgebra o R A) :
    kauffmanBracketEquiv o hF R A (Canon.SkeinAlgebra.mulHom o R A x y) =
      Skein.SkeinAlgebra.mul (Manifold.Orientation.ofOther o) R A
        (kauffmanBracketEquiv o hF R A x) (kauffmanBracketEquiv o hF R A y) :=
  map_mul (kauffmanBracketEquiv o hF R A) x y

end Published2.Links.SkeinAlgebra

end
