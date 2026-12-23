/-
The Gauss sum of the squares of Weyl's product over an alcove.
-/
import Canon.Lemmas.FurtherNotions.LensSeries.AlcoveFold
import Canon.Lemmas.FurtherNotions.LensSeries.WeylGaussSum
import Canon.Lemmas.Tilting.Linkage.Separation

/-!
# The Gauss sum of the squares of Weyl's product over an alcove

Summed over the weights of the root lattice in the alcove at an odd prime `p`, the squares of Weyl's
product times the powers `f ((μ, μ + 2ρ) / 2)` of `exp (2 π i / p)` give a product over the positive
roots times an exponential sum of the form.

## Main results

* `FurtherNotions.LensSeries.sum_alcove_character_mul_qWeylProduct_sq`
-/

noncomputable section

open Finset OhtsukiGauss QuantumGroup QuantumGroup.CartanDatum

namespace FurtherNotions.LensSeries

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The square of Weyl's product depends on the square of the parameter alone. -/
theorem qWeylProduct_sq_eq_of_sq_eq {K : Type*} [Field K] {u v : Kˣ} (hC : C.IsFiniteType)
    (h : u ^ 2 = v ^ 2) (y : I → ℤ) : C.qWeylProduct u y ^ 2 = C.qWeylProduct v y ^ 2 := by
  have key : ∀ (u : Kˣ) (m : ℤ), (((u ^ m : Kˣ) : K) - ((u ^ (-m) : Kˣ) : K)) ^ 2 =
      (((u ^ 2) ^ m : Kˣ) : K) - 2 + (((u ^ 2) ^ (-m) : Kˣ) : K) := fun u m => by
    have h1 : ((u ^ m : Kˣ) : K) * ((u ^ (-m) : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [← zpow_natCast u 2, ← zpow_mul, ← zpow_mul, mul_comm, mul_comm _ (-m), zpow_mul, zpow_mul,
      zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    linear_combination -2 * h1
  rw [C.qWeylProduct_eq_prod _ hC, C.qWeylProduct_eq_prod _ hC, ← prod_pow, ← prod_pow]
  exact prod_congr rfl fun β _ => by rw [key, key, h]

variable [DecidableEq I]

/-- The Casimir number `(β, β + 2ρ)` is invariant under the Weyl group acting around `-ρ`. -/
theorem form_add_twoRho_eq_of_apply (hC : C.IsFiniteType) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) {β γ : I → ℤ} (h : C.toWeight γ + C.rho = w (C.toWeight β + C.rho)) :
    C.form γ (C.toWeight γ + C.toWeight C.twoRho) =
      C.form β (C.toWeight β + C.toWeight C.twoRho) := by
  have key : ∀ β : I → ℤ, C.index * C.form β (C.toWeight β + C.toWeight C.twoRho) =
      C.scaledWeightForm (C.toWeight β + C.rho) (C.toWeight β + C.rho) -
        C.scaledWeightForm C.rho C.rho := fun β => by
    rw [← scaledWeightForm_toWeight_left, hC.toWeight_twoRho, two_smul]
    simp only [scaledWeightForm_add_left, scaledWeightForm_add_right,
      C.scaledWeightForm_comm C.rho (C.toWeight β)]
    ring
  refine mul_left_cancel₀ (C.index_pos hC).ne' ?_
  rw [key, key, h, scaledWeightForm_apply_apply_of_mem_weylGroup C hw]

/-- **The sum over an alcove.** For a simply laced simple Lie algebra and an odd prime `p`, with
`ζ = exp (2 π i / p)`: summed over the weights `μ` of the root lattice in the alcove at `p`, the
squares of Weyl's product at `μ + ρ` times `ζ ^ (f ((μ, μ + 2ρ) / 2))`. -/
theorem sum_alcove_character_mul_qWeylProduct_sq {p : ℕ} [hp : Fact p.Prime]
    (hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p) (hC : C.IsSimple)
    (hd : ∀ i, C.d i = 1) (hp2 : p ≠ 2) (h0 : (0 : I → ℤ) ∈ C.alcove p) {A : Finset (I → ℤ)}
    (hA : ∀ β, β ∈ A ↔ C.toWeight β ∈ C.alcove p) {f : ZMod p} (hf : f ≠ 0) :
    ∑ β ∈ A, character hζ (f / 2 *
        (C.form β (C.toWeight β + C.toWeight C.twoRho) : ℤ)) *
        C.qWeylProduct (charUnit hζ 2⁻¹) (C.toWeight β + C.rho) ^ 2 =
      character hζ (-(f * (C.form C.twoRho C.rho : ℤ) / 4)) *
        (∏ β ∈ hC.1.finite_positiveRoots.toFinset,
          (character hζ (-((C.form β C.rho : ℤ) / f)) - 1)) *
        ∑ b : I → ZMod p, character hζ (f / 2 * residueForm C p b b) := by
  have hfin := hC.1
  have := hfin.finite_weylGroup
  set u := charUnit hζ 2⁻¹ with hu
  have hu2 := val_charUnit_two_inv_sq hζ hp2
  set F : (I → ℤ) → ℂ := fun β => character hζ (f / 2 *
    (C.form β (C.toWeight β + C.toWeight C.twoRho) : ℤ)) *
      C.qWeylProduct u (C.toWeight β + C.rho) ^ 2 with hF
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := C.weylGroup)).ne' :
    (Nat.card C.weylGroup : ℂ) ≠ 0) ?_
  rw [← sum_character_mul_qWeylProduct_sq hζ hd hfin hp2 hf]
  refine card_mul_sum_alcove_root hC hd h0 hA F (fun β γ h => ?_) (fun w hw β γ h => ?_)
    fun β h => ?_
  · have hc : (fun i => (β i : ZMod p)) = fun i => (γ i : ZMod p) := funext fun i =>
      sub_eq_zero.1 (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h i)
    have hc' : (fun i => ((β + C.twoRho) i : ZMod p)) = fun i => ((γ + C.twoRho) i : ZMod p) := by
      funext i
      rw [Pi.add_apply, Pi.add_apply, Int.cast_add, Int.cast_add, congrFun hc i]
    have hq : C.toWeight β + C.rho = C.toWeight γ + C.rho + C.toWeight (β - γ) := by
      rw [toWeight_sub]
      abel
    simp only [hF]
    rw [← toWeight_add, ← toWeight_add, intCast_form_toWeight hd, intCast_form_toWeight hd, hc, hc',
      hq, C.qWeylProduct_add_toWeight u hfin fun i => by
        rw [orderOf_charUnit_two_inv_sq hζ hp2, hd i, Nat.cast_one, mul_one]
        exact h i]
  · simp only [hF]
    rw [form_add_twoRho_eq_of_apply hfin hw h, h, C.qWeylProduct_apply u hfin hw, mul_pow,
      ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one,
      one_mul]
  · have hη : (((Units.mk0 (Complex.exp (Real.pi * Complex.I / p)) (Complex.exp_ne_zero _)) ^ 2 :
        ℂˣ)) = u ^ 2 := by
      refine Units.ext (Eq.trans ?_ hu2.symm)
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine hfin.isRegularAt_of_qWeylProduct_ne_zero (ζ := Units.mk0 _ (Complex.exp_ne_zero _)) rfl
      hp.out.pos fun h1 => h ?_
    have h3 := qWeylProduct_sq_eq_of_sq_eq hfin hη (C.toWeight β + C.rho)
    rw [h1, zero_pow two_ne_zero] at h3
    simp only [hF]
    rw [← h3, mul_zero]

end FurtherNotions.LensSeries

end
