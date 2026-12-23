import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The dimension of a space of linear maps between isomorphic modules

For modules over a ring `R` that also carry a commuting action of a semiring `K`, the `K`-module
of `R`-linear maps from `X` to `Y` has the same dimension as the one from `X'` to `Y'` when
`X ≃ X'` and `Y ≃ Y'` over `R`, provided the second isomorphism is compatible with `K`.
-/

/-- Isomorphic modules have spaces of linear maps of the same dimension. -/
theorem LinearEquiv.finrank_linearMap_congr {K R X X' Y Y' : Type*} [Semiring K] [Semiring R]
    [AddCommMonoid X] [AddCommMonoid X'] [AddCommMonoid Y] [AddCommMonoid Y'] [Module R X]
    [Module R X'] [Module R Y] [Module R Y'] [Module K Y] [Module K Y'] [SMulCommClass R K Y]
    [SMulCommClass R K Y'] (e₁ : X ≃ₗ[R] X') (e₂ : Y ≃ₗ[R] Y')
    (h : ∀ (c : K) (y : Y), e₂ (c • y) = c • e₂ y) :
    Module.finrank K (X →ₗ[R] Y) = Module.finrank K (X' →ₗ[R] Y') :=
  LinearEquiv.finrank_eq
    { e₁.arrowCongrAddEquiv e₂ with
      map_smul' := fun c f => by
        ext x
        simp [LinearEquiv.arrowCongrAddEquiv, h] }
