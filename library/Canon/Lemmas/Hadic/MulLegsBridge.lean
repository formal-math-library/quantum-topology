import Canon.Hadic.Antipode
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.FormalSeries
import Canon.Lemmas.Hadic.MulLegs

/-!
# Multiplication of legs on the completed tensor square of formal series

For an algebra `U` over a commutative ring `k`, the completed tensor square of the algebra
`U[[h]]` of formal series maps to the series `(U ⊗ U)[[h]]` by
`Hadic.FormalSeries.tensorSquare`.  A map `a ⊗̂ b ↦ f₀(a) f₁(b)` of the completed tensor square
(`Hadic.mulMap`) and the map of `(U ⊗ U)[[h]]` with the same legs (`Hadic.FormalSeries.mulLegs`)
agree along it.

## Main statements

* `Hadic.FormalSeries.mulLegs_tensorSquare`: `mulLegs k ![f₀, f₁] (tensorSquare k U z)` is
  `mulMap k f₀ f₁ z`.
-/

open PowerSeries

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- The map of the series over the tensor square `U ⊗ U` with the legs `f₀`, `f₁`, applied to
the image of an element `z` of the completed tensor square of `U[[h]]`, is the value at `z` of
the map `a ⊗̂ b ↦ f₀(a) f₁(b)`. -/
theorem mulLegs_tensorSquare (f₀ f₁ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U)
    (z : completedTensor k (FormalSeries U) (FormalSeries U)) :
    mulLegs k ![f₀, f₁] (tensorSquare k U z) = mulMap k f₀ f₁ z := by
  have h : mulLegs k ![f₀, f₁] ∘ₗ (tensorSquare k U).toLinearMap = mulMap k f₀ f₁ :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, tensorSquare, tensorLift_tmul,
        mulLegs_map_single_two, mulMap_tmul]
  exact LinearMap.congr_fun h z

end FormalSeries

end Hadic
