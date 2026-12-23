/-
Two contractions of Kuperberg's rule over Nichols' algebra `E(2)`.
-/
import Canon.Lemmas.Kuperberg.NicholsTwoObject
import Canon.Lemmas.Kuperberg.ObjectBridge

/-!
# Two contractions over Nichols' algebra

For the system of integrals `Kuperberg.nicholsTwoIntegrals ℚ` of the eight-dimensional Hopf
algebra `E(2)`, and for one lower and one upper circle with the indices `0`:

* `contraction_finger`: two crossings met in the same order, with the powers `-3` and `-2` of the
  antipode, have the scalar `8`;
* `contraction_circles`: without crossings the scalar is `0`.
-/

open CategoryTheory MonoidalCategory Hopf Kuperberg
open scoped MonObj ComonObj HopfObj

universe w v u

namespace FurtherProofs.KuperbergExponent

/-- One lower and one upper circle without crossings: the counit of the twisted cointegral,
followed by the twisted integral of the unit. -/
theorem contraction_no_crossing {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [Preadditive C] {H : C} [HopfObj H] (P : Integrals H)
    {X : Type w} [DecidableEq X] (m m' : ℤ) (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m, ([] : List X))] [(m', [])] n t =
      (P.twistedCointegral m ≫ ε) ≫ η ≫ P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m, ([] : List X))]).Perm
      (List.flatMap Prod.snd [(m', ([] : List X))]) := List.Perm.refl []
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  change ((λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m ≫ ε ≫ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ ≫ 𝟙 _ ≫
      ((λ_ (𝟙_ C)).inv ≫ ((η ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  simp [unitors_equal, unitors_inv_equal]

/-- Over `E(2)`, one lower and one upper circle without crossings have the scalar `0`: the counit
of the cointegral is `0`. -/
theorem contraction_circles {X : Type w} [DecidableEq X] (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction (nicholsTwoIntegrals ℚ) [(0, ([] : List X))] [(0, [])]
      n t = 0 := by
  rw [contraction_no_crossing, Integrals.twistedCointegral_zero_eq]
  have h : (nicholsTwoIntegrals ℚ).rightCointegral ≫ ε[(fgObject ℚ (NicholsTwo ℚ)).X] = 0 := by
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.counit (R := ℚ)
      ((1 : ℚ) • (NicholsTwo.xy + NicholsTwo.cxy : NicholsTwo ℚ)) = 0
    rw [one_smul, NicholsTwo.counit_integral]
  rw [h, Limits.zero_comp]

/-- The scalar of two endomorphisms between the cointegral and the integral of `E(2)`. -/
theorem nicholsTwo_scalar (g₀ g₁ : NicholsTwo ℚ →ₗ[ℚ] NicholsTwo ℚ) :
    (nicholsTwoIntegrals ℚ).rightCointegral ≫ Δ[(fgObject ℚ (NicholsTwo ℚ)).X] ≫
        (fgEnd g₀ ⊗ₘ fgEnd g₁) ≫ μ[(fgObject ℚ (NicholsTwo ℚ)).X] ≫
        (nicholsTwoIntegrals ℚ).rightIntegral =
      NicholsTwo.coeffXYLin (LinearMap.mul' ℚ (NicholsTwo ℚ) (TensorProduct.map g₀ g₁
        (Coalgebra.comul (NicholsTwo.xy + NicholsTwo.cxy)))) • 𝟙 (𝟙_ (FGModuleCat ℚ)) :=
  fgVector_comul_tensorHom_mul_fgForm _ g₀ g₁ _

/-- Over `E(2)`, one lower and one upper circle with two crossings met in the same order, with the
powers `-3` and `-2` of the antipode, have the scalar `8`. -/
theorem contraction_finger :
    Integrals.IsDiagramValue.contraction (nicholsTwoIntegrals ℚ) [(0, [(0 : Fin 2), 1])]
      [(0, [0, 1])] ![-3, -2] ![0, 0] = (8 : ℚ) • 𝟙 _ := by
  have h (n : ℤ) : (nicholsTwoIntegrals ℚ).crossing n 0 =
      fgEnd (antipodeEquiv ℚ (NicholsTwo ℚ) ^ n).toLinearMap := by
    have h0 : endZPow (nicholsTwoIntegrals ℚ).tilt 0 = 1 := pow_zero _
    rw [Integrals.crossing, h0, mul_one, endZPow_fgObject_antipode]
  have h4 : antipodeEquiv ℚ (NicholsTwo ℚ) ^ 4 = 1 := LinearEquiv.ext NicholsTwo.antipode_pow_four
  have h3 : antipodeEquiv ℚ (NicholsTwo ℚ) ^ (-3 : ℤ) = antipodeEquiv ℚ (NicholsTwo ℚ) := by
    rw [zpow_neg, inv_eq_iff_mul_eq_one]
    exact h4
  have h2 : antipodeEquiv ℚ (NicholsTwo ℚ) ^ (-2 : ℤ) =
      antipodeEquiv ℚ (NicholsTwo ℚ) * antipodeEquiv ℚ (NicholsTwo ℚ) := by
    rw [zpow_neg, inv_eq_iff_mul_eq_one]
    exact h4
  rw [Integrals.contraction_crossings, Integrals.twistedCointegral_zero_eq,
    Integrals.twistedIntegral_zero_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h]
  rw [nicholsTwo_scalar, h2, h3]
  congr 1
  have h1 (a : NicholsTwo ℚ) : antipodeEquiv ℚ (NicholsTwo ℚ) a = HopfAlgebra.antipode ℚ a := rfl
  simp [h1]
  norm_num

end FurtherProofs.KuperbergExponent
