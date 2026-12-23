/-
The cup product form of a closed oriented surface in the proofs is the official one.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Lemmas.Links2.Proofs.RealCohomology.First

/-!
# The cup product form of a surface

The proofs attach to a closed oriented surface `S` the bilinear form `S.cupForm` on its first real
cohomology, made of homomorphisms on first homology.  Officially the cup product pairing is a
relation `BordismB.ClosedOrientedManifold.IsCupPairing` between a closed oriented manifold and a
bilinear map on the singular cohomology.  On surfaces, with real coefficients, the two agree along
the isomorphism `Published2.Links.RealCohomology.singularEquiv` of the two cohomologies.

## Main result

* `Published2.Links.CupProduct.isCupPairing_iff_cupForm`
-/

open AlgebraicTopology BordismB.ClosedOrientedManifold

noncomputable section

namespace Published2.Links.CupProduct

/-- For every closed oriented surface `S`, a bilinear form `β` on its first real singular cohomology
is the official cup product pairing `(a, b) ↦ ⟨a ∪ b, [S]⟩` exactly when its values are those of
the form `S.cupForm` of the proofs. -/
theorem isCupPairing_iff_cupForm (S : Canon.ClosedOrientedManifold 2)
    (β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    (ofOther S).IsCupPairing (p := 1) (q := 1) ℝ β ↔
      ∀ a b, β a b = S.cupForm (RealCohomology.singularEquiv S.carrier a)
        (RealCohomology.singularEquiv S.carrier b) :=
  ((ofOther S).isIntersectionForm_iff_other β).trans LinearMap.ext_iff₂

end Published2.Links.CupProduct

end
