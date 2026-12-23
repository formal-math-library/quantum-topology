/-
The antipode of a Hopf algebra and convolution inverses: composing an algebra homomorphism with
the antipode inverts it for the convolution product, and the antipode reverses the coproduct.
-/
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The antipode and convolution inverses

Let `C` be a Hopf algebra over a commutative semiring `R`, with antipode `S`, and let `A` be an
`R`-algebra. The linear maps `C → A` form a ring under the convolution product
`(f * g) x = ∑ f x₁ * g x₂` (Mathlib's `WithConv`).

* `Hopf.toConv_comp_antipode_mul`, `Hopf.toConv_mul_comp_antipode`: for an algebra homomorphism
  `f : C → A`, the map `f ∘ S` is a two-sided convolution inverse of `f`.
* `Hopf.comul_comp_antipode`, `Hopf.comul_antipode`: `Δ (S x) = (S ⊗ S) (flip (Δ x))`.
* `Hopf.comul_antipode_eq_sum`: the same for a chosen expression `Δ x = ∑ lᵢ ⊗ rᵢ`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {R C A : Type*} [CommSemiring R] [Semiring C] [HopfAlgebra R C] [Semiring A] [Algebra R A]

/-- For an algebra homomorphism `f` out of a Hopf algebra, `f ∘ S` is a left inverse of `f` for
the convolution product. -/
theorem toConv_comp_antipode_mul (f : C →ₐ[R] A) :
    toConv (f.toLinearMap ∘ₗ antipode R) * toConv f.toLinearMap = 1 := by
  ext c
  rw [(ℛ R c).convMul_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  simp_rw [← map_mul, ← map_sum]
  rw [sum_antipode_mul_eq_algebraMap_counit (ℛ R c)]
  simp [LinearMap.convOne_def]

/-- For an algebra homomorphism `f` out of a Hopf algebra, `f ∘ S` is a right inverse of `f` for
the convolution product. -/
theorem toConv_mul_comp_antipode (f : C →ₐ[R] A) :
    toConv f.toLinearMap * toConv (f.toLinearMap ∘ₗ antipode R) = 1 := by
  ext c
  rw [(ℛ R c).convMul_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  simp_rw [← map_mul, ← map_sum]
  rw [sum_mul_antipode_eq_algebraMap_counit (ℛ R c)]
  simp [LinearMap.convOne_def]

variable (R C) in
/-- The antipode of a Hopf algebra reverses the coproduct: `Δ ∘ S = (S ⊗ S) ∘ flip ∘ Δ`. Both
sides are convolution inverses of `Δ`. -/
theorem comul_comp_antipode :
    comul ∘ₗ antipode R =
      TensorProduct.map (antipode R) (antipode R) ∘ₗ (TensorProduct.comm R C C).toLinearMap ∘ₗ
        (comul : C →ₗ[R] C ⊗[R] C) := by
  set i₁ : C →ₐ[R] C ⊗[R] C := Algebra.TensorProduct.includeLeft
  set i₂ : C →ₐ[R] C ⊗[R] C := Algebra.TensorProduct.includeRight
  have h1 : toConv (comul : C →ₗ[R] C ⊗[R] C) =
      toConv i₁.toLinearMap * toConv i₂.toLinearMap := by
    ext c
    rw [(ℛ R c).convMul_apply]
    simp [i₁, i₂, (ℛ R c).eq]
  have h2 : toConv (TensorProduct.map (antipode R) (antipode R) ∘ₗ
      (TensorProduct.comm R C C).toLinearMap ∘ₗ (comul : C →ₗ[R] C ⊗[R] C)) =
      toConv (i₂.toLinearMap ∘ₗ antipode R) * toConv (i₁.toLinearMap ∘ₗ antipode R) := by
    ext c
    rw [(ℛ R c).convMul_apply]
    simp [i₁, i₂, ← (ℛ R c).eq]
  have h3 : toConv (TensorProduct.map (antipode R) (antipode R) ∘ₗ
      (TensorProduct.comm R C C).toLinearMap ∘ₗ (comul : C →ₗ[R] C ⊗[R] C)) *
      toConv (comul : C →ₗ[R] C ⊗[R] C) = 1 := by
    rw [h1, h2, mul_assoc, ← mul_assoc (toConv (i₁.toLinearMap ∘ₗ antipode R)),
      toConv_comp_antipode_mul, one_mul, toConv_comp_antipode_mul]
  apply WithConv.toConv_injective
  exact (left_inv_eq_right_inv h3 LinearMap.comul_right_inv).symm

/-- `Δ (S x) = (S ⊗ S) (flip (Δ x))`: the antipode of a Hopf algebra is an anti-coalgebra map. -/
theorem comul_antipode (x : C) :
    comul (antipode R x) =
      TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R C C (comul x)) :=
  LinearMap.congr_fun (comul_comp_antipode R C) x

/-- If `Δ x = ∑ lᵢ ⊗ rᵢ` then `Δ (S x) = ∑ S rᵢ ⊗ S lᵢ`. -/
theorem comul_antipode_eq_sum {ι : Type*} {x : C} (s : Finset ι) (l r : ι → C)
    (hx : comul x = ∑ i ∈ s, l i ⊗ₜ[R] r i) :
    comul (antipode R x) = ∑ i ∈ s, antipode R (r i) ⊗ₜ[R] antipode R (l i) := by
  rw [comul_antipode, hx]
  simp

end Hopf
