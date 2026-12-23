import Canon.Lemmas.SharedLemmasB.Proofs.MultivariableAlexander
import Canon.Manifold3.AlexanderNorm

/-!
# Alexander polynomials of a group over a lattice and of a space

The Alexander polynomials of a space `X` are the orders of the homology of its maximal free
abelian covering, over the group ring of `H = H₁(X; ℤ)/torsion`.  The multivariable Alexander
polynomials of a group with a homomorphism to `ℤⁿ` are the orders of its first homology with
coefficients in the Laurent polynomials.  Once `H` is given coordinates in `ℤⁿ`, the two are the
same polynomials for the fundamental group of `X` and the coordinates of the class of a loop.

## Main results

* `Published3.Links.MultivariableAlexander.isAlexanderPolynomial_iff`
-/

open AddMonoidAlgebra Manifold3

namespace Published3.Links.MultivariableAlexander

variable {X : Type} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- **The Alexander polynomials agree.** Let `α` be coordinates in `ℤⁿ` on the first homology of
`X` modulo torsion, and let `φ` send a loop to the coordinates of its class. Then `Δ` is an
Alexander polynomial of `X` exactly when, written in these coordinates, it is a multivariable
Alexander polynomial of the fundamental group with `φ`. -/
theorem isAlexanderPolynomial_iff (α : FreeFirstHomology X x₀ ≃+ (Fin n → ℤ))
    (φ : FundamentalGroup X x₀ →* Multiplicative (Fin n → ℤ))
    (hφ : ∀ g, (φ g).toAdd = α (freeClass (Additive.ofMul (Abelianization.of g))))
    (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) :
    IsAlexanderPolynomial x₀ Δ ↔ Canon.IsMultivariableAlexanderPolynomial φ (mapDomain α Δ) := by
  have hβ : ∀ g, (φ g).toAdd = (α.trans (AddEquiv.neg _)) (deckClass X x₀ g).toAdd := fun g => by
    rw [hφ]
    exact (neg_neg (α _)).symm.trans (congrArg Neg.neg (map_neg α _).symm)
  have hs : Function.Surjective φ := fun v => by
    obtain ⟨g, hg⟩ := deckClass_surjective (x₀ := x₀)
      (Multiplicative.ofAdd ((α.trans (AddEquiv.neg _)).symm v.toAdd))
    exact ⟨g, Multiplicative.toAdd.injective (by
      rw [hβ, hg, toAdd_ofAdd, AddEquiv.apply_symm_apply])⟩
  have hΔ : mapDomain (fun v => -v) (mapDomain α Δ) =
      mapDomainRingEquiv ℤ (α.trans (AddEquiv.neg _)) Δ := by
    ext : 1
    exact Finsupp.mapDomain_comp.symm
  rw [SharedLemmasB.MultivariableAlexander.isMultivariableAlexanderPolynomial_iff φ hs, hΔ]
  exact (Alexander.isOrder_multiModule_congr (deckClass X x₀) deckClass_surjective φ hs
    (MulEquiv.refl _) _ hβ Δ).symm

end Published3.Links.MultivariableAlexander
