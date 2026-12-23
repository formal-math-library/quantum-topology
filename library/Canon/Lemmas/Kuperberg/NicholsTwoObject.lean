/-
A system of integrals of the Hopf object of Nichols' algebra `E(2)`, and the scalar of its
contraction with two crossings.
-/
import Canon.Lemmas.Kuperberg.NamedValues
import Canon.Lemmas.Kuperberg.ObjectCode
import Canon.Lemmas.Hopf.NicholsTwo

/-!
# The Hopf object of Nichols' algebra `E(2)`

* `Kuperberg.nicholsTwoIntegrals k`: the system of integrals of the Hopf object of `E(2)` in
  which both integrals are the coordinate along `x y` and both cointegrals are the two-sided
  integral `x y + c x y` of the algebra.
* `Kuperberg.fgVector_comul_tensorHom_mul_fgForm`: on the Hopf object of a finite-dimensional
  Hopf algebra, the scalar `∑ f(g₀(e₁) g₁(e₂))` of the coproduct of a vector, two endomorphisms
  side by side, the product and a form.
* `Kuperberg.nicholsTwoIntegrals_comul_antipodeInv_mul`: for `E(2)`, with the inverse of the
  antipode on the second factor, this scalar is `8`, the dimension.
-/

universe u

namespace Kuperberg

open CategoryTheory MonoidalCategory Hopf
open scoped MonObj ComonObj

section FG

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- On the Hopf object of a Hopf algebra, the scalar `∑ f(g₀(e₁) g₁(e₂))` attached to an element
`e`, two linear endomorphisms `g₀`, `g₁` and a linear form `f`: the coproduct, the two
endomorphisms side by side, the product and the form. -/
theorem fgVector_comul_tensorHom_mul_fgForm (e : A) (g₀ g₁ : A →ₗ[k] A) (f : A →ₗ[k] k) :
    fgVector e ≫ Δ[(fgObject k A).X] ≫ (fgEnd g₀ ⊗ₘ fgEnd g₁) ≫ μ[(fgObject k A).X] ≫
      fgForm f =
      f (LinearMap.mul' k A (TensorProduct.map g₀ g₁ (Coalgebra.comul e))) •
        𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change f (LinearMap.mul' k A (TensorProduct.map g₀ g₁ (Coalgebra.comul ((1 : k) • e)))) =
    f (LinearMap.mul' k A (TensorProduct.map g₀ g₁ (Coalgebra.comul e))) • (1 : k)
  rw [one_smul, smul_eq_mul, mul_one]

end FG

section NicholsTwo

variable (k : Type u) [Field k]

/-- The system of integrals of the Hopf object of Nichols' algebra `E(2)`, which is unimodular:
the right and the left integral are the coordinate along `x y`, and the right and the left
cointegral are `x y + c x y`. -/
noncomputable def nicholsTwoIntegrals : Integrals (Hopf.fgObject k (NicholsTwo k)).X where
  rightIntegral := fgForm NicholsTwo.coeffXYLin
  leftIntegral := fgForm NicholsTwo.coeffXYLin
  rightCointegral := fgVector (NicholsTwo.xy + NicholsTwo.cxy)
  leftCointegral := fgVector (NicholsTwo.xy + NicholsTwo.cxy)
  comul_rightIntegral := (comul_fgForm_whiskerRight_iff _).2 fun a =>
    NicholsTwo.lid_rTensor_coeffXYLin_comul a
  comul_leftIntegral := (comul_whiskerLeft_fgForm_iff _).2 fun a =>
    NicholsTwo.rid_lTensor_coeffXYLin_comul a
  rightCointegral_mul := (fgVector_whiskerRight_mul_iff _).2 fun a => NicholsTwo.integral_mul a
  leftCointegral_mul := (whiskerLeft_fgVector_mul_iff _).2 fun a => NicholsTwo.mul_integral a
  rightCointegral_rightIntegral := (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp)
  leftCointegral_rightIntegral := (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp)
  rightCointegral_leftIntegral := (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp)

/-- For the system of integrals of `E(2)`: the coproduct of the right cointegral `e`, the
inverse of the antipode on the second factor, the product and the right integral `μ` give the
scalar `∑ μ(e₁ S⁻¹(e₂)) = Tr(S⁻¹ ∘ S) = 8`, the dimension of `E(2)`. -/
theorem nicholsTwoIntegrals_comul_antipodeInv_mul :
    (nicholsTwoIntegrals k).rightCointegral ≫ Δ[(fgObject k (NicholsTwo k)).X] ≫
        (fgEnd LinearMap.id ⊗ₘ fgEnd (antipodeEquiv k (NicholsTwo k)).symm.toLinearMap) ≫
        μ[(fgObject k (NicholsTwo k)).X] ≫ (nicholsTwoIntegrals k).rightIntegral =
      (8 : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  change fgVector (NicholsTwo.xy + NicholsTwo.cxy : NicholsTwo k) ≫ _ ≫ _ ≫ _ ≫
    fgForm NicholsTwo.coeffXYLin = _
  rw [fgVector_comul_tensorHom_mul_fgForm]
  have he : IsRightIntegral k (NicholsTwo.xy + NicholsTwo.cxy : NicholsTwo k) := fun a =>
    NicholsTwo.integral_mul a
  have hμ : IsRightIntegralOn k (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) := fun a =>
    NicholsTwo.lid_rTensor_coeffXYLin_comul a
  have h1 : (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k)
      (NicholsTwo.xy + NicholsTwo.cxy) = 1 := by
    simp
  have h := Hopf.trace_comp_antipode_eq_apply_mul'_map_comul he hμ h1
    (antipodeEquiv k (NicholsTwo k)).symm.toLinearMap
  have hid : (antipodeEquiv k (NicholsTwo k)).symm.toLinearMap ∘ₗ HopfAlgebra.antipode k =
      LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp
  rw [hid, LinearMap.trace_id, NicholsTwo.finrank_eq] at h
  rw [← h]
  norm_num

end NicholsTwo

end Kuperberg
