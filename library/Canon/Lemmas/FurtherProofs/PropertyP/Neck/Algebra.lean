/-
Quaternions: the equations between the holonomies of a critical point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The equations between the holonomies

A critical point of the perturbed Chern-Simons function on the product of a circle and a surface has
two unit quaternions `U`, `V`, the holonomies of the loops which carry the perturbation.  Once round
the circle each is multiplied by the exponential of a multiple of the imaginary part of the other,
and conjugated by the holonomy `T` of the circle.  When `T * T = -1` and the multiples are small,
both are real.

## Main results

* `FurtherProofs.PropertyP.im_eq_zero_of_holonomy`.
-/

open scoped Quaternion
open NormedSpace

noncomputable section

namespace FurtherProofs.PropertyP

theorem star_exp_mul_exp {a : ℍ[ℝ]} (ha : a.re = 0) : star (exp a) * exp a = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_exp, ha]
  simp

/-- If `T * T = -1`, conjugation by `T` is an involution, and where it inverts the exponential of a
short imaginary quaternion it changes its sign. -/
theorem conj_eq_neg_of_exp {T a : ℍ[ℝ]} (hT : T * T = -1) (ha : a.re = 0) (ha' : ‖a‖ < Real.pi)
    (h : exp a * -(T * exp a * T) = 1) : T * a * T = a := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  have h1 := Quaternion.exp_of_re_eq_zero a ha
  have hn : 0 < ‖a‖ := norm_pos_iff.2 h0
  have hs : Real.sin ‖a‖ / ‖a‖ ≠ 0 := (div_pos (Real.sin_pos_of_pos_of_lt_pi hn ha') hn).ne'
  have h2 : -(T * exp a * T) = star (exp a) := by
    rw [← one_mul (-(T * exp a * T)), ← star_exp_mul_exp ha, mul_assoc, h, mul_one]
  have hsa : star a = -a := Quaternion.star_eq_neg.2 ha
  rw [h1, star_add, Quaternion.star_coe, Quaternion.star_smul, hsa, mul_add, add_mul,
    ← Quaternion.coe_commutes, mul_assoc, hT, mul_smul_comm, smul_mul_assoc, neg_add, mul_neg_one,
    neg_neg, smul_neg, add_right_inj, neg_inj] at h2
  exact smul_right_injective _ hs h2

/-- The square of a unit quaternion is the exponential of a long imaginary quaternion only if its
imaginary part is long. -/
theorem norm_im_le_of_mul_self_eq_exp {V a : ℍ[ℝ]} (hV : ‖V‖ = 1) (ha : a.re = 0)
    (h : star V * star V = exp a) : 2 * ‖V.im‖ ≤ ‖a‖ := by
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := sq_re_add_sq_norm_im V
  have h3 : (star V * star V).re = V.re ^ 2 - ‖V.im‖ ^ 2 := by
    rw [sq ‖V.im‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp
    ring
  have h4 : (exp a).re = Real.cos ‖a‖ := by rw [Quaternion.exp_of_re_eq_zero a ha]; simp [ha]
  have h5 := Real.one_sub_sq_div_two_le_cos (x := ‖a‖)
  rw [hV] at h2
  rw [h3, h4] at h1
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg a) |>.2
  nlinarith

/-- Two square roots `T`, `T'` of `-1` are conjugate, by a quaternion which commutes with those
that anticommute with both. -/
theorem exists_conj_of_mul_self {T T' W : ℍ[ℝ]} (hT : T * T = -1) (hT' : T' * T' = -1)
    (hW : W ≠ 0) (h : T * W = -(W * T)) : ∃ c : ℍ[ℝ], c ≠ 0 ∧ T * c = c * T' ∧
      ∀ X, T * X = -(X * T) → T' * X = -(X * T') → W * X = X * W → X * c = c * X := by
  rcases eq_or_ne T' (-T) with rfl | hne
  · exact ⟨W, hW, by rw [h, mul_neg], fun X _ _ hX => hX.symm⟩
  refine ⟨1 - T * T', fun h0 => hne ?_, ?_, fun X hX hX' _ => ?_⟩
  · have h1 : T * (T * T') = T * 1 := by rw [← sub_eq_zero.1 h0]
    rw [← mul_assoc, hT, mul_one] at h1
    rw [← h1]
    simp
  · rw [mul_sub, sub_mul, ← mul_assoc, hT, mul_assoc T, hT']
    noncomm_ring
  · have h1 : X * (T * T') = T * T' * X := by
      rw [mul_assoc, hX', mul_neg, ← mul_assoc T, hX, neg_mul, neg_neg, mul_assoc]
    rw [mul_sub, sub_mul, h1, one_mul, mul_one]

/-- **Two pairs of anticommuting square roots of `-1`** are conjugate. -/
theorem exists_conj_pair {T V T' V' : ℍ[ℝ]} (hT : T * T = -1) (hV : V * V = -1)
    (h : T * V = -(V * T)) (hT' : T' * T' = -1) (hV' : V' * V' = -1) (h' : T' * V' = -(V' * T')) :
    ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ T * c = c * T' ∧ V * c = c * V' := by
  have hne : ∀ {X : ℍ[ℝ]}, X * X = -1 → X ≠ 0 := fun hX h0 => by simp [h0] at hX
  obtain ⟨c₁, h1, h2, -⟩ := exists_conj_of_mul_self hT hT' (hne hV) h
  obtain ⟨c₂, h3, h4, h5⟩ := exists_conj_of_mul_self (T := V) (T' := c₁ * V' * c₁⁻¹) (W := T) hV
    (by
      have h6 : c₁ * V' * c₁⁻¹ * (c₁ * V' * c₁⁻¹) = c₁ * (V' * V') * c₁⁻¹ := by
        simp [mul_assoc, h1]
      rw [h6, hV']
      simp [h1]) (hne hT) (by rw [h, neg_neg])
  have h8 : c₁⁻¹ * T = T' * c₁⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ h1, mul_assoc, h2, inv_mul_cancel_left₀ h1]
  have h9 : c₁ * V' * c₁⁻¹ * T = -(T * (c₁ * V' * c₁⁻¹)) := by
    rw [mul_assoc, h8, ← mul_assoc T, ← mul_assoc T, h2, ← mul_assoc, mul_assoc c₁ V',
      mul_assoc c₁ T', h', mul_neg, neg_mul, neg_neg]
  have h6 : T * c₂ = c₂ * T := h5 T (by rw [h, neg_neg]) h9 rfl
  have h7 : c₂ * c₁ ≠ 0 := mul_ne_zero h3 h1
  refine ⟨(‖c₂ * c₁‖⁻¹ : ℝ) • (c₂ * c₁), ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h7)]
  · rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, h6, mul_assoc, h2, mul_assoc]
  · rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, h4]
    simp [mul_assoc, h1]

/-- **The equations between the holonomies** of a critical point have only real solutions. -/
theorem im_eq_zero_of_holonomy {U V T : ℍ[ℝ]} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hT : T * T = -1)
    {k l : ℝ} (hk : k ≠ 0) (hk2 : |k| < 2) (hl : l ≠ 0) (hl2 : |l| < 2)
    (h1 : -(T * U * T) = U * exp (k • V.im))
    (h2 : -(T * V * T) = V * exp (l • (-(T * U * T)).im)) : U.im = 0 ∧ V.im = 0 := by
  have hstar : ∀ {X : ℍ[ℝ]}, ‖X‖ = 1 → star X * X = 1 := fun h => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]
    simp
  have hmul : ∀ X Y : ℍ[ℝ], -(T * (X * Y) * T) = -(T * X * T) * -(T * Y * T) := fun X Y => by
    have h : T * X * T * (T * Y * T) = T * X * (T * T) * Y * T := by noncomm_ring
    rw [neg_mul_neg, h, hT]
    noncomm_ring
  have hinv : ∀ X : ℍ[ℝ], -(T * -(T * X * T) * T) = X := fun X => by
    have h : -(T * -(T * X * T) * T) = T * T * X * (T * T) := by noncomm_ring
    rw [h, hT]
    simp
  -- the exponential in an equation of this kind is inverted by `T`
  have key : ∀ {X a : ℍ[ℝ]}, ‖X‖ = 1 → a.re = 0 → ‖a‖ < 2 → -(T * X * T) = X * exp a →
      T * a * T = a := fun {X a} hX ha ha2 h => by
    refine conj_eq_neg_of_exp hT ha (ha2.trans_le Real.two_le_pi) ?_
    have h3 : X = X * (exp a * -(T * exp a * T)) := by
      conv_lhs => rw [← hinv X, h, hmul, h, mul_assoc]
    rw [← one_mul (exp a * _), ← hstar hX, mul_assoc, ← h3]
  have hre : ∀ X : ℍ[ℝ], -(T * (X.re : ℍ[ℝ]) * T) = X.re := fun X => by
    rw [← Quaternion.coe_commutes, mul_assoc, hT]
    simp
  have hstar' : ∀ {X : ℍ[ℝ]}, T * X.im * T = X.im → -(T * X * T) = star X := fun {X} h => by
    conv_lhs => rw [← X.re_add_im, mul_add, add_mul, neg_add, hre, h]
    conv_rhs => rw [← X.re_add_im, star_add, Quaternion.star_coe]
    rw [show star X.im = -X.im from Quaternion.star_eq_neg.2 X.re_im]
  have hle : ∀ {X : ℍ[ℝ]}, ‖X‖ = 1 → ‖X.im‖ ≤ 1 := fun {X} h => h ▸ norm_im_le X
  have hv : ‖k • V.im‖ < 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg k) (hle hV)).trans_lt hk2
  have h3 := key hU (by simp) hv h1
  rw [mul_smul_comm, smul_mul_assoc] at h3
  have hV' := hstar' (smul_right_injective _ hk h3)
  have hT1 : ‖T‖ * ‖T‖ = 1 := by rw [← norm_mul, hT, norm_neg, norm_one]
  have hn : ‖-(T * U * T)‖ = 1 := by
    rw [norm_neg, norm_mul, norm_mul, hU, mul_one, hT1]
  have hu : ‖l • (-(T * U * T)).im‖ < 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg l) (hle hn)).trans_lt hl2
  have h4 := key hV (by simp) hu h2
  rw [mul_smul_comm, smul_mul_assoc] at h4
  have hU' := hstar' (smul_right_injective _ hl h4)
  rw [hinv] at hU'
  have hU2 : -(T * U * T) = star U := by
    conv_rhs => rw [hU', star_star]
  rw [hU2] at h1 h2
  rw [hV'] at h2
  have hsq : ∀ {X a : ℍ[ℝ]}, ‖X‖ = 1 → star X = X * exp a → star X * star X = exp a :=
    fun {X a} hX h => by
      conv_lhs => rw [h, ← mul_assoc, ← h, hstar hX, one_mul]
  have h5 := norm_im_le_of_mul_self_eq_exp hU (a := k • V.im) (by simp) (hsq hU h1)
  have h6 := norm_im_le_of_mul_self_eq_exp hV (a := l • (star U).im) (by simp) (hsq hV h2)
  rw [norm_smul, Real.norm_eq_abs] at h5 h6
  have h7 : ‖(star U).im‖ = ‖U.im‖ := by simp
  rw [h7] at h6
  have h8 : ‖U.im‖ = 0 := by
    nlinarith [norm_nonneg U.im, norm_nonneg V.im, abs_nonneg k, abs_nonneg l]
  have h9 : ‖V.im‖ = 0 := by
    nlinarith [norm_nonneg U.im, norm_nonneg V.im, abs_nonneg k, abs_nonneg l]
  exact ⟨norm_eq_zero.1 h8, norm_eq_zero.1 h9⟩

end FurtherProofs.PropertyP
