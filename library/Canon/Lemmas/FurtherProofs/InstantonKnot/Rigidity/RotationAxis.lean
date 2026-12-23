/-
The axis of a rotation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.HolonomyWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeModel

/-!
# The axis of a rotation

`FurtherProofs.InstantonKnot.rotationAxis r` is smooth and equivariant under conjugation. On unit
quaternions its length is at most one, and it is the direction of the imaginary part where this has
at least the length `r`. At such a unit quaternion it varies at most with twice the inverse of the
length of the imaginary part.
-/

open scoped ContDiff Quaternion
open FurtherProofs.PropertyP (imaginaryPart norm_im_le realPart sq_re_add_sq_norm_im)

namespace FurtherProofs.InstantonKnot

variable {r : ℝ} {h h' : ℍ[ℝ]}

/-- The number under the root in the length of the axis is positive. -/
theorem rotationAxis_pos (hr : 0 < r) (y : ℝ) :
    0 < r ^ 2 + Real.smoothTransition (2 * y / r ^ 2 - 1) * (y - r ^ 2) := by
  have hr2 : 0 < r ^ 2 := by positivity
  rcases le_total y (r ^ 2 / 2) with hy | hy
  · have : 2 * y / r ^ 2 ≤ 1 := (div_le_one hr2).2 (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  · have h₀ := Real.smoothTransition.nonneg (2 * y / r ^ 2 - 1)
    have h₁ := Real.smoothTransition.le_one (2 * y / r ^ 2 - 1)
    nlinarith

theorem contDiff_rotationAxis (hr : 0 < r) : ContDiff ℝ ∞ (rotationAxis r) := by
  have h₀ (h : ℍ[ℝ]) := (rotationAxis_pos hr (1 - h.re ^ 2)).ne'
  have hre : ContDiff ℝ ∞ fun h : ℍ[ℝ] => h.re := realPart.contDiff
  refine ((ContDiff.sqrt ?_ h₀).inv fun _ => ?_).smul imaginaryPart.contDiff
  · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (by fun_prop))
  · exact (Real.sqrt_pos.2 (rotationAxis_pos hr _)).ne'

theorem rotationAxis_conj (r : ℝ) {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    rotationAxis r (q * h * star q) = q * rotationAxis r h * star q := by
  have e : (q * h * star q).re ^ 2 = h.re ^ 2 := by
    have h₁ := sq_re_add_sq_norm_im (q * h * star q)
    rw [im_conj hq] at h₁
    simp only [norm_mul, Quaternion.norm_star, hq, one_mul, mul_one] at h₁
    linarith [sq_re_add_sq_norm_im h]
  rw [rotationAxis, rotationAxis, e, im_conj hq, mul_smul_comm, smul_mul_assoc]

/-- The axis of a unit quaternion is its imaginary part, divided by a number which is at least its
length and, if it is not the length, at most `r`. -/
theorem exists_rotationAxis_eq (hh : ‖h‖ = 1) (hr : 0 < r) : ∃ n > 0,
    rotationAxis r h = n⁻¹ • h.im ∧ ‖h.im‖ ≤ n ∧ (n ≤ r ∨ n = ‖h.im‖) := by
  have e : 1 - h.re ^ 2 = ‖h.im‖ ^ 2 := by
    have := sq_re_add_sq_norm_im h
    rw [hh] at this
    linarith
  refine ⟨_, Real.sqrt_pos.2 (rotationAxis_pos hr (1 - h.re ^ 2)), rfl, ?_⟩
  rw [e]
  rcases le_total ‖h.im‖ r with ha | ha
  · have hs : ‖h.im‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have h₀ := Real.smoothTransition.nonneg (2 * ‖h.im‖ ^ 2 / r ^ 2 - 1)
    have h₁ := Real.smoothTransition.le_one (2 * ‖h.im‖ ^ 2 / r ^ 2 - 1)
    exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), .inl (Real.sqrt_le_iff.2 ⟨hr.le, by nlinarith⟩)⟩
  · have hs : 1 ≤ ‖h.im‖ ^ 2 / r ^ 2 :=
      (one_le_div (by positivity)).2 (pow_le_pow_left₀ hr.le ha 2)
    rw [Real.smoothTransition.one_of_one_le (by rw [mul_div_assoc]; linarith), one_mul,
      add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
    exact ⟨le_rfl, .inr rfl⟩

theorem rotationAxis_eq (hh : ‖h‖ = 1) (hr : 0 < r) (hr' : r ≤ ‖h.im‖) :
    rotationAxis r h = ‖h.im‖⁻¹ • h.im := by
  obtain ⟨n, -, e, hn, hn'⟩ := exists_rotationAxis_eq hh hr
  rw [e, hn'.elim (fun h' => (h'.trans hr').antisymm hn) id]

theorem norm_rotationAxis_le (hh : ‖h‖ = 1) (hr : 0 < r) : ‖rotationAxis r h‖ ≤ 1 := by
  obtain ⟨n, hn0, e, hn, -⟩ := exists_rotationAxis_eq hh hr
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_le_one₀ hn0]
  exact hn

theorem norm_rotationAxis_sub_le (hh : ‖h‖ = 1) (hh' : ‖h'‖ = 1) (hr : 0 < r)
    (hr' : r ≤ ‖h'.im‖) :
    ‖rotationAxis r h - rotationAxis r h'‖ ≤ 2 * ‖h - h'‖ / ‖h'.im‖ := by
  obtain ⟨n, hn0, e, hn, hn'⟩ := exists_rotationAxis_eq hh hr
  have hb : 0 < ‖h'.im‖ := hr.trans_le hr'
  have hs : ‖h.im - h'.im‖ ≤ ‖h - h'‖ := by
    rw [← Quaternion.im_sub]
    exact norm_im_le _
  have key : |n⁻¹ - ‖h'.im‖⁻¹| * ‖h.im‖ ≤ ‖h'.im‖⁻¹ * ‖h.im - h'.im‖ := by
    have ha := abs_norm_sub_norm_le h.im h'.im
    rcases hn' with h₁ | rfl
    · have h₂ : n⁻¹ * ‖h.im‖ ≤ 1 := (inv_mul_le_one₀ hn0).2 hn
      have h₃ : ‖h'.im‖⁻¹ * ‖h'.im‖ = 1 := inv_mul_cancel₀ hb.ne'
      rw [abs_of_nonneg (sub_nonneg.2 (inv_anti₀ hn0 (h₁.trans hr')))]
      nlinarith [mul_le_mul_of_nonneg_left ((neg_abs_le _).trans' (neg_le_neg ha))
        (inv_nonneg.2 hb.le)]
    · rw [inv_sub_inv hn0.ne' hb.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hn0 hb)]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ha (inv_nonneg.2 hb.le))
      field_simp
  rw [e, rotationAxis_eq hh' hr hr']
  calc ‖n⁻¹ • h.im - ‖h'.im‖⁻¹ • h'.im‖
      = ‖(n⁻¹ - ‖h'.im‖⁻¹) • h.im + ‖h'.im‖⁻¹ • (h.im - h'.im)‖ := by
        congr 1
        module
    _ ≤ |n⁻¹ - ‖h'.im‖⁻¹| * ‖h.im‖ + ‖h'.im‖⁻¹ * ‖h.im - h'.im‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 hb.le)]
    _ ≤ 2 * ‖h - h'‖ / ‖h'.im‖ := by
        rw [div_eq_inv_mul]
        nlinarith [mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hb.le)]

end FurtherProofs.InstantonKnot
