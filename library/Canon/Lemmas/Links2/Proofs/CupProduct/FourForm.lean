/-
The cup product form of a closed oriented 4-manifold in the proofs is the official one.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureHom

/-!
# The cup product form of a 4-manifold

The proofs about the oriented bordism group of dimension four attach to a closed oriented 4-manifold
`M` the rational bilinear form `BordismPresentation.Signature.fourForm M` on its middle cohomology.
Officially the cup product pairing is the relation `BordismB.ClosedOrientedManifold.IsCupPairing`.
In dimension four, with rational coefficients, the form of the proofs is the only bilinear map with
this relation to `M`.

## Main result

* `Published2.Links.CupProduct.isCupPairing_iff_eq_fourForm`
-/

open AlgebraicTopology BordismPresentation.Signature

namespace Published2.Links.CupProduct

/-- For every closed oriented 4-manifold `M`, a bilinear form `β` on its second rational singular
cohomology is the official cup product pairing `(a, b) ↦ ⟨a ∪ b, [M]⟩` exactly when it is the form
`fourForm M` of the proofs. -/
theorem isCupPairing_iff_eq_fourForm (M : BordismB.ClosedOrientedManifold 4)
    (β : LinearMap.BilinForm ℚ (singularCohomologyB ℚ M.carrier ℚ 2)) :
    M.IsCupPairing (p := 2) (q := 2) ℚ β ↔ β = fourForm M :=
  ⟨fun h => BordismB.ClosedOrientedManifold.IsCupPairing.eq (k := 2) h (isCupPairing_fourForm M),
    fun h => h ▸ isCupPairing_fourForm M⟩

end Published2.Links.CupProduct
