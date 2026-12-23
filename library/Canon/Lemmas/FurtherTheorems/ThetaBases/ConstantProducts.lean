import Canon.Cluster.Scattering.MiddleProduct

/-!
# The constants are closed under the products of theta functions

In each of the middle cluster algebras the constants `k · ϑ_0` are closed under the product.
-/

namespace FurtherTheorems.ThetaBases

open Cluster.ScatteringDiagram

/-- If `ϑ_0` is the unit of a product on the vector space with the basis `ϑ_p`, `p ∈ Θ`, then the
product of the constants `k · ϑ_0` is a restriction of it. -/
theorem isRestrictedProduct_zero {L k : Type*} [Zero L] [CommRing k] {Θ : Set L}
    {α : (p q r : L) → k → Prop} {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : IsRestrictedProduct Θ α mul) (h₀ : 0 ∈ Θ)
    (hone : ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u)
    {mul' : (({0} : Set L) →₀ k) →ₗ[k] (({0} : Set L) →₀ k) →ₗ[k] (({0} : Set L) →₀ k)}
    (hmul' : ∀ p q r, mul' (Finsupp.single p 1) (Finsupp.single q 1) r = 1) :
    IsRestrictedProduct Θ α mul' := by
  have h0 : ∀ p : ({0} : Set L), p.1 = 0 := fun p => p.2
  refine ⟨Set.singleton_subset_iff.2 h₀, fun p q r hr => ?_, fun p q r => ?_⟩
  · rw [h0 p, h0 q]
    by_cases hΘ : r ∈ Θ
    · have hr0 : (⟨0, h₀⟩ : Θ) ≠ ⟨r, hΘ⟩ := fun e => hr (congrArg Subtype.val e).symm
      simpa [hone, hr0] using hmul.2.2 ⟨0, h₀⟩ ⟨0, h₀⟩ ⟨r, hΘ⟩
    · exact hmul.2.1 ⟨0, h₀⟩ ⟨0, h₀⟩ r hΘ
  · rw [h0 p, h0 q, h0 r, hmul']
    simpa [hone] using hmul.2.2 ⟨0, h₀⟩ ⟨0, h₀⟩ ⟨0, h₀⟩

end FurtherTheorems.ThetaBases
