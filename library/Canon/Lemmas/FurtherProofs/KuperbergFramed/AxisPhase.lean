/-
Turns about the first axis as complex numbers of length one.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePath

/-!
# Turns about the first axis

The turn about the first axis is the action of a complex number `z` of length one. As a rotation,
and in products `z⁻¹ q z`, it depends continuously on the square of this number.

## Main results

* `continuousOn_rotor_coe`, `continuousOn_inv_mul_mul`: the rotation and the products.
* `inv_mul_mul_eq`: the products for numbers which differ by a factor and by a sign.
-/

open Set Manifold3.KKT
open scoped Quaternion Real

namespace FurtherProofs.KuperbergFramed

/-- The turn as a complex number. -/
theorem axisTurn_eq_coe (a : ℝ) :
    axisTurn a (EuclideanSpace.single 0 1) = ((Circle.exp a : ℂ) : ℍ[ℝ]) := by
  ext <;> simp [axisTurn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The square of a complex number of length one, and its length. -/
theorem re_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 ∧
    ((z ^ 2 : Circle) : ℂ).re = (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 ∧
      ((z ^ 2 : Circle) : ℂ).im = 2 * (z : ℂ).re * (z : ℂ).im := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [Circle.coe_pow, sq (z : ℂ), Complex.mul_re, Complex.mul_im]
  exact ⟨by linarith, by ring, by ring⟩

/-- It is a unit quaternion. -/
theorem normSq_coe_circle (z : Circle) : Quaternion.normSq ((z : ℂ) : ℍ[ℝ]) = 1 := by
  simpa [Quaternion.normSq_def'] using (re_im_sq z).1

/-- The conjugate, multiplied by the complex number. -/
theorem mul_inv_mul_mul (z s : Circle) (q : ℍ[ℝ]) :
    ((z : ℂ) : ℍ[ℝ]) * ((((z⁻¹ : Circle) : ℂ) : ℍ[ℝ]) * q * ((z : ℂ) : ℍ[ℝ]) * ((s : ℂ) : ℍ[ℝ])) =
      q * (((z * s : Circle) : ℂ) : ℍ[ℝ]) := by
  have h : ((z : ℂ) : ℍ[ℝ]) * (((z⁻¹ : Circle) : ℂ) : ℍ[ℝ]) = 1 := by
    rw [← Quaternion.coeComplex_mul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
      Quaternion.coeComplex_one]
  rw [Circle.coe_mul, Quaternion.coeComplex_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, h, one_mul,
    mul_assoc]

/-- The conjugate of a quaternion by a complex number of length one. -/
theorem inv_mul_mul_apply (z : Circle) (q : ℍ[ℝ]) :
    (((z⁻¹ : Circle) : ℂ) : ℍ[ℝ]) * q * ((z : ℂ) : ℍ[ℝ]) = (q.re : ℍ[ℝ]) + imag !₂[q.imI,
      ((z ^ 2 : Circle) : ℂ).re * q.imJ + ((z ^ 2 : Circle) : ℂ).im * q.imK,
      -(((z ^ 2 : Circle) : ℂ).im * q.imJ) + ((z ^ 2 : Circle) : ℂ).re * q.imK] := by
  obtain ⟨h1, h2, h3⟩ := re_im_sq z
  rw [h2, h3, Circle.coe_inv_eq_conj]
  ext
  · simp
    linear_combination q.re * h1
  · simp
    linear_combination q.imI * h1
  · simp
    ring
  · simp
    ring

variable {X : Type*} [TopologicalSpace X] {z : X → Circle} {q : X → ℍ[ℝ]} {S : Set X}

/-- **The conjugate depends continuously on the square** of the complex number. -/
theorem continuousOn_inv_mul_mul (hz : ContinuousOn (fun x => z x ^ 2) S) (hq : ContinuousOn q S) :
    ContinuousOn (fun x => ((((z x)⁻¹ : Circle) : ℂ) : ℍ[ℝ]) * q x * ((z x : ℂ) : ℍ[ℝ])) S := by
  have h1 : ContinuousOn (fun x => ((z x ^ 2 : Circle) : ℂ)) S :=
    continuous_subtype_val.comp_continuousOn hz
  have h2 := Complex.continuous_re.comp_continuousOn h1
  have h3 := Complex.continuous_im.comp_continuousOn h1
  have h4 := Quaternion.continuous_imJ.comp_continuousOn hq
  have h5 := Quaternion.continuous_imK.comp_continuousOn hq
  simp only [inv_mul_mul_apply]
  refine (Quaternion.continuous_coe.comp_continuousOn (Quaternion.continuous_re.comp_continuousOn
    hq)).add (continuous_imag.comp_continuousOn ((PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.2 fun i => ?_)))
  fin_cases i
  exacts [Quaternion.continuous_imI.comp_continuousOn hq, (h2.mul h4).add (h3.mul h5),
    (h3.mul h4).neg.add (h2.mul h5)]

/-- **The rotation depends continuously on the square** of the complex number. -/
theorem continuousOn_rotor_coe (hz : ContinuousOn (fun x => z x ^ 2) S) :
    ContinuousOn (fun x => rotor ((z x : ℂ) : ℍ[ℝ])) S := by
  refine continuousOn_clm_apply.2 fun v => ?_
  have h1 : ContinuousOn (fun x => ((z x ^ 2 : Circle) : ℂ)) S :=
    continuous_subtype_val.comp_continuousOn hz
  have h2 := Complex.continuous_re.comp_continuousOn h1
  have h3 := Complex.continuous_im.comp_continuousOn h1
  have h4 : ∀ x, rotor ((z x : ℂ) : ℍ[ℝ]) v = !₂[v 0,
      ((z x ^ 2 : Circle) : ℂ).re * v 1 - ((z x ^ 2 : Circle) : ℂ).im * v 2,
      ((z x ^ 2 : Circle) : ℂ).im * v 1 + ((z x ^ 2 : Circle) : ℂ).re * v 2] := fun x => by
    obtain ⟨h5, h6, h7⟩ := re_im_sq (z x)
    rw [h6, h7, rotor_apply]
    ext i
    fin_cases i
    · simp
      linear_combination v 0 * h5
    · simp
      ring
    · simp
      ring
  simp only [h4]
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  exacts [continuousOn_const, (h2.mul continuousOn_const).sub (h3.mul continuousOn_const),
    (h3.mul continuousOn_const).add (h2.mul continuousOn_const)]

/-- Complex numbers of length one with equal squares are equal up to the sign. -/
theorem coe_eq_or_of_sq_eq {z w : Circle} (h : z ^ 2 = w ^ 2) : (z : ℂ) = w ∨ (z : ℂ) = -w :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← Circle.coe_pow, h, Circle.coe_pow])

/-- The rotation depends on the square. -/
theorem rotor_coe_eq_of_sq_eq {z w : Circle} (h : z ^ 2 = w ^ 2) :
    rotor ((z : ℂ) : ℍ[ℝ]) = rotor ((w : ℂ) : ℍ[ℝ]) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rcases coe_eq_or_of_sq_eq h with h1 | h1
  · rw [h1]
  · rw [h1, rotor_apply, rotor_apply]
    ext i
    fin_cases i <;> simp <;> ring

/-- **The conjugates by numbers which differ by a factor and by a sign.** -/
theorem inv_mul_mul_eq {z w b s : Circle} (h : z ^ 2 = (b * w) ^ 2) (q : ℍ[ℝ]) :
    (((w⁻¹ : Circle) : ℂ) : ℍ[ℝ]) * (q * (((b * s : Circle) : ℂ) : ℍ[ℝ])) * ((w : ℂ) : ℍ[ℝ]) =
      ((b : ℂ) : ℍ[ℝ]) * ((((z⁻¹ : Circle) : ℂ) : ℍ[ℝ]) * q * ((z : ℂ) : ℍ[ℝ])) *
        ((s : ℂ) : ℍ[ℝ]) := by
  have hb := Circle.coe_ne_zero b
  have hw := Circle.coe_ne_zero w
  have h1 : ((b : ℂ) : ℍ[ℝ]) * ((((z⁻¹ : Circle) : ℂ) : ℍ[ℝ]) * q * ((z : ℂ) : ℍ[ℝ])) *
      ((s : ℂ) : ℍ[ℝ]) = ((b * (z : ℂ)⁻¹ : ℂ) : ℍ[ℝ]) * q * ((z * s : ℂ) : ℍ[ℝ]) := by
    rw [Quaternion.coeComplex_mul, Quaternion.coeComplex_mul, Circle.coe_inv]
    simp only [mul_assoc]
  have h2 : (((w⁻¹ : Circle) : ℂ) : ℍ[ℝ]) * (q * (((b * s : Circle) : ℂ) : ℍ[ℝ])) *
      ((w : ℂ) : ℍ[ℝ]) = (((w : ℂ)⁻¹ : ℂ) : ℍ[ℝ]) * q * ((b * w * s : ℂ) : ℍ[ℝ]) := by
    rw [mul_right_comm (b : ℂ), Quaternion.coeComplex_mul _ (w : ℂ), Circle.coe_inv, Circle.coe_mul]
    simp only [mul_assoc]
  rw [h1, h2]
  rcases coe_eq_or_of_sq_eq h with h3 | h3
  · rw [h3, Circle.coe_mul, mul_inv, mul_inv_cancel_left₀ hb]
  · have h4 : (b : ℂ) * (z : ℂ)⁻¹ = -1 * (w : ℂ)⁻¹ := by
      rw [h3, Circle.coe_mul, inv_neg, mul_inv, mul_neg, mul_inv_cancel_left₀ hb, neg_one_mul]
    have h5 : (z * s : ℂ) = -1 * (b * w * s) := by
      rw [h3, Circle.coe_mul]
      ring
    have h6 : ((-1 : ℂ) : ℍ[ℝ]) = -1 := by ext <;> simp
    rw [h4, h5, Quaternion.coeComplex_mul (-1), Quaternion.coeComplex_mul (-1), h6, neg_one_mul,
      neg_one_mul, neg_mul, neg_mul_neg]

end FurtherProofs.KuperbergFramed
