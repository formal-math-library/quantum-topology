/-
The cup product pairing of the tests of the signature is the official cup product on a chain.
-/
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct
import Canon.Manifold.Models.ClosedBallSignature

/-!
# The cup product pairing of relative cocycles on a chain

The tests of the signature pair two real relative cocycles of the middle degree by evaluating their
cup product on an integral chain.  On every relative cycle this is the value of the official
relative cup product of the two classes.

## Main results

* `Published2.Links.Cohomology.evalChain_triadCupProduct_eq`
-/

open AlgebraicTopology

namespace Published2.Links.Cohomology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A subset is open in its union with itself. -/
theorem isOpen_preimage_union_self (S : Set X) : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ S)) := by
  convert isOpen_univ
  exact Set.eq_univ_of_forall fun x => x.2.elim id id

/-- **The pairings agree**: the pairing that the tests of the signature attach to a relative cycle
`z` takes on two relative cocycles the value on `z` of the official relative cup product of their
classes. -/
theorem evalChain_triadCupProduct_eq (S : Set X) {m : ℕ} {z : singularChain X (m + m)}
    (hz : singularChainBoundary X (m + m) z ∈
      singularChainsIn X S (m + m - 1) ⊔ singularChainsIn X S (m + m - 1))
    (φ ψ : relativeCocycles ℝ X ℝ S m) :
    relativeCohomology.evalChain ℝ ℝ z (singularChainsIn_sup_le_union S S _ hz)
        (triadCupProduct (LinearMap.mul ℝ ℝ) (isOpen_preimage_union_self S)
          (isOpen_preimage_union_self S) (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ)) =
      Manifold.SignatureTest.cupPairing S z φ ψ :=
  evalChain_triadCupProduct_mk (LinearMap.mul ℝ ℝ) _ _ φ ψ z hz

end Published2.Links.Cohomology
