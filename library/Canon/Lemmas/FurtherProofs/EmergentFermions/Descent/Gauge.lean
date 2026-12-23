/-
The Bockstein homomorphism of a twist times a character changes a cocycle of a supergroup like a
change of its fermion layer.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A character as a change of the fermion layer

Let `χ` be a character of a group with values in the nonzero complex numbers. Its square roots fail
to be a character by signs, a cocycle `w` of degree two with values in the bits. The Bockstein
homomorphism of a twist `t` times `χ` is the sign of `(t + w) w`, up to a coboundary.

## Main statements

* `FurtherProofs.EmergentFermions.exists_pair_of_character`: the signs and the cochain.
-/

open Complex

namespace FurtherProofs.EmergentFermions

/-- Signs with integral exponents. -/
theorem neg_one_zpow_eq_pow_val (n : ℤ) : (-1 : ℂˣ) ^ n = (-1) ^ (n : ZMod 2).val := by
  rw [← zpow_natCast, ZMod.val_intCast]
  exact zpow_eq_zpow_emod' n neg_one_sq

/-- The Bockstein homomorphism of the twist times a character is a change of the fermion layer, up
to a coboundary. -/
theorem exists_pair_of_character {G : Type} [Group G] {c : CentralInvolution G}
    {b : G → ZMod 2} (hb : ∀ e g, b (c.shift e g) = b g + e)
    {χ : G → Additive ℂˣ} (hχ : ∀ g h, χ (g * h) = χ g + χ h) (hχ' : χ c.elt = 0) :
    ∃ (w : G → G → ZMod 2) (f : G → G → G → Additive ℂˣ),
      (∀ e e' g h, w (c.shift e g) (c.shift e' h) = w g h) ∧
      (∀ g h k, w h k + w (g * h) k + w g (h * k) + w g h = 0) ∧ IsBasicTriple c f ∧
      ∀ g h k l, -bitBockstein b g h k • χ l = tripleCoboundary f g h k l +
        Additive.ofMul ((-1) ^ ((bitTwist b g h + w g h) * w k l).val) := by
  have hs : ∀ e g, χ (c.shift e g) = χ g := fun e g => by
    obtain rfl | rfl := bit_cases e <;> simp [hχ, hχ']
  obtain ⟨θ, hθ⟩ : ∃ θ : Additive ℂˣ → ℂ, ∀ x, exp (2 * (Real.pi * I * θ x)) = x.toMul := by
    refine ⟨fun x => log x.toMul / (2 * Real.pi * I), fun x => ?_⟩
    rw [show 2 * (Real.pi * I * (log x.toMul / (2 * Real.pi * I))) = log x.toMul by
      field_simp [Real.pi_ne_zero], exp_log x.toMul.ne_zero]
  have hC : ∀ g h, ∃ n : ℤ, θ (χ g) + θ (χ h) - θ (χ (g * h)) = n := fun g h => by
    have h1 : exp (2 * (Real.pi * I * θ (χ g)) + 2 * (Real.pi * I * θ (χ h)) -
        2 * (Real.pi * I * θ (χ (g * h)))) = 1 := by
      rw [exp_sub, exp_add, hθ, hθ, hθ, hχ, toMul_add, Units.val_mul, div_self]
      exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h1
    exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination hn)⟩
  choose C hC using hC
  let η : G → Additive ℂˣ := fun g =>
    .ofMul (Units.mk0 (exp (Real.pi * I * θ (χ g))) (exp_ne_zero _))
  have hη : ∀ g, η g + η g = χ g := fun g => by
    refine Additive.toMul.injective (Units.ext ?_)
    rw [← hθ (χ g), two_mul, exp_add]
    rfl
  have hω : ∀ g h, η g + η h - η (g * h) = .ofMul ((-1) ^ C g h) := fun g h => by
    rw [sub_eq_iff_eq_add]
    refine Additive.toMul.injective (Units.ext ?_)
    change exp _ * exp _ = (((-1) ^ C g h : ℂˣ) : ℂ) * exp _
    rw [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, ← exp_pi_mul_I, ← exp_int_mul,
      ← exp_add, ← exp_add, ← hC]
    ring_nf
  have hCs : ∀ e e' g h, C (c.shift e g) (c.shift e' h) = C g h := fun e e' g h => by
    have h1 := hC (c.shift e g) (c.shift e' h)
    rw [hs, hs, c.shift_mul_shift, hs, hC] at h1
    exact_mod_cast h1.symm
  have hCc : ∀ g h k, C h k - C (g * h) k + C g (h * k) - C g h = 0 := fun g h k => by
    have h1 : ((C h k - C (g * h) k + C g (h * k) - C g h : ℤ) : ℂ) = 0 := by
      push_cast
      simp only [← hC, mul_assoc]
      ring
    exact_mod_cast h1
  refine ⟨fun g h => C g h, fun g h k => -((bitTwist b g h).val + C g h) • η k,
    fun e e' g h => congrArg _ (hCs e e' g h), fun g h k => ?_, fun e e' e'' g h k => ?_,
    fun g h k l => ?_⟩
  · have h1 := congrArg (Int.cast : ℤ → ZMod 2) (hCc g h k)
    push_cast at h1
    simpa only [CharTwo.sub_eq_add] using h1
  · simp only [bitTwist_shift hb, hCs, η, hs]
  · have h1 : ∀ m n : ℤ, Additive.ofMul ((-1) ^ ((m : ZMod 2) * n).val : ℂˣ) =
        m • Additive.ofMul ((-1) ^ n : ℂˣ) := fun m n => by
      rw [← Int.cast_mul, ← neg_one_zpow_eq_pow_val, mul_comm, zpow_mul, ofMul_zpow]
    have h2 := h1 ((bitTwist b g h).val + C g h) (C k l)
    rw [← hω] at h2
    push_cast at h2
    rw [ZMod.natCast_zmod_val] at h2
    rw [h2, ← hη l]
    simp only [tripleCoboundary]
    linear_combination (norm := module) -two_mul_bitBockstein b g h k • η l + hCc g h k • η l

end FurtherProofs.EmergentFermions
