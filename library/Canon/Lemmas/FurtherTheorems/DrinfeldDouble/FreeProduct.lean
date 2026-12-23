/-
The product of the Drinfeld double as the product of the quotient of a free product.
-/
import Canon.Lemmas.Checks.Hopf.DrinfeldDouble

/-!
# The product of the Drinfeld double and the free product

Let `H` be a finite-dimensional Hopf algebra over a field `k`. Etingof, Gelaki, Nikshych and
Ostrik define the double of `H` in Section 7.14 of *Tensor categories* as the quotient of the free
product of the algebras `H` and `H*` by the relation `f h = ∑ ⟨f₁, S⁻¹ h₁⟩ ⟨f₃, h₃⟩ h₂ f₂`, which
is `Checks.DrinfeldDouble.Exchange`. The product `Hopf.DrinfeldDouble.mul` is given by a formula on
`H* ⊗ H`; it is the product of that quotient.

## Main results

* `Hopf.DrinfeldDouble.existsUnique_map_mul_iff`: homomorphisms of `H` and of `H*` to an algebra
  extend to a multiplicative map for this product, in one way, exactly when they satisfy the
  relation.
-/

open Checks.DrinfeldDouble

namespace Hopf.DrinfeldDouble

variable {k H B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [Ring B]
  [Algebra k B]

/-- The product of the double is the product of the quotient of the free product of `H` and `H*`
by the exchange relation: homomorphisms `u` of `H` and `v` of `H*` to an algebra extend to a linear
map on `H* ⊗ H` that carries this product to the product of the algebra, and then in one way,
exactly when they satisfy the relation. -/
theorem existsUnique_map_mul_iff (u : H →ₐ[k] B) (v : Dual k H →ₐ[k] B) :
    (∃! w : Carrier k H →ₗ[k] B, (∀ s t, w (mul k H s t) = w s * w t) ∧
        (∀ h, w (inr k H h) = u h) ∧ ∀ f, w (inl k H f) = v f) ↔
      Exchange u.toLinearMap v.toLinearMap := by
  constructor
  · rintro ⟨w, ⟨hw, hu, hv⟩, -⟩ f h
    have h1 := congrArg w (exchange_inr_inl f h)
    simpa only [map_sum, mul_def, hw, hv, hu, AlgHom.toLinearMap_apply] using h1
  · intro hrel
    obtain ⟨χ, ⟨hu, hv⟩, huniq⟩ := existsUnique_algHom u v hrel
    refine ⟨χ.toLinearMap, ⟨fun s t => map_mul χ s t, hu, hv⟩, fun w ⟨hw, hwu, hwv⟩ => ?_⟩
    have h1 : w (1 : DrinfeldDouble k H) = 1 := by
      rw [← inr_one, hwu, map_one]
    exact congrArg AlgHom.toLinearMap (huniq (AlgHom.ofLinearMap w h1 hw) ⟨hwu, hwv⟩)

end Hopf.DrinfeldDouble
