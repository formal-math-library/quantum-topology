/-
Circles round two holes of the plane, as the circles of one pencil.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Upright
import Canon.Lemmas.Skein.TwoCentre.Charts

/-!
# A pencil of circles round two holes

A Möbius map carries the circles round the origin to the circles of Apollonius of the points `9 / 5`
and `-9 / 5` of the real axis.  The circles of radius `12 / 5` round `3` and `-3` belong to them.

## Main definitions and results

* `FurtherNotions.KirbySlide.pencil`: the Möbius map.
* `FurtherNotions.KirbySlide.range_pencil`: the two circles of radius `12 / 5`.
-/

open Set Function TopologicalSpace Skein.CircleBand
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

/-- The Möbius map that carries the circles round `0` to the circles of Apollonius of the points
`9 / 5` and `-9 / 5`. -/
def pencil (ζ : ℂ) : ℂ :=
  9 / 5 * ((1 - ζ) / (1 + ζ))

variable {ζ ζ' : ℂ}

/-- The derivative of the Möbius map. -/
theorem hasDerivAt_pencil (h : 1 + ζ ≠ 0) : HasDerivAt pencil (-(18 / 5) / (1 + ζ) ^ 2) ζ := by
  have h1 := (((hasDerivAt_id' ζ).const_sub 1).div ((hasDerivAt_id' ζ).const_add 1) h).const_mul
    (9 / 5 : ℂ)
  refine h1.congr_deriv ?_
  field_simp
  ring

/-- The Möbius map is injective away from its pole. -/
theorem pencil_inj (h : 1 + ζ ≠ 0) (h' : 1 + ζ' ≠ 0) (e : pencil ζ = pencil ζ') : ζ = ζ' := by
  rw [pencil, pencil] at e
  field_simp at e
  linear_combination -e / 2

/-- The Möbius map commutes with complex conjugation. -/
theorem pencil_conj (ζ : ℂ) : pencil ((starRingEnd ℂ) ζ) = (starRingEnd ℂ) (pencil ζ) := by
  simp only [pencil, map_mul, map_div₀, map_sub, map_add, map_one, map_ofNat]

/-- The square of the absolute value of `a + b ζ` for real `a` and `b`. -/
theorem norm_add_mul_sq (ζ : ℂ) (a b : ℝ) :
    ‖(a : ℂ) + b * ζ‖ ^ 2 = a ^ 2 + 2 * a * b * ζ.re + b ^ 2 * ‖ζ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- The square of the absolute value of `1 + ζ`. -/
theorem norm_one_add_sq (ζ : ℂ) : ‖1 + ζ‖ ^ 2 = 1 + 2 * ζ.re + ‖ζ‖ ^ 2 := by
  have h := norm_add_mul_sq ζ 1 1
  simpa using h

/-- The square of the absolute value of `1 + ζ`, written out, is positive away from the pole. -/
theorem one_add_pos (h : 1 + ζ ≠ 0) : 0 < 1 + 2 * ζ.re + ‖ζ‖ ^ 2 := by
  rw [← norm_one_add_sq]
  exact pow_pos (norm_pos_iff.2 h) 2

/-- The distance of an image point from a point of the real axis. -/
theorem norm_pencil_add_sq (h : 1 + ζ ≠ 0) (c : ℝ) :
    ‖pencil ζ + c‖ ^ 2 * (1 + 2 * ζ.re + ‖ζ‖ ^ 2) =
      (c + 9 / 5) ^ 2 + 2 * (c ^ 2 - 81 / 25) * ζ.re + (c - 9 / 5) ^ 2 * ‖ζ‖ ^ 2 := by
  have h1 : (pencil ζ + c) * (1 + ζ) = (c + 9 / 5 : ℝ) + (c - 9 / 5 : ℝ) * ζ := by
    rw [pencil]
    field_simp
    push_cast
    ring
  rw [← norm_one_add_sq, ← mul_pow, ← norm_mul, h1, norm_add_mul_sq]
  ring

/-- A complex number of absolute value `r` is `r` times a point of the unit circle. -/
theorem exists_curve_eq {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ = r) : ∃ s, z = r * curve s := by
  have h : z / r ∈ range curve := by
    rw [range_curve]
    show ‖z / r‖ = 1
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by rw [hs, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]⟩

/-- A positive multiple `r` of a point of the unit circle has the absolute value `r`. -/
theorem norm_mul_curve {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : ‖(r : ℂ) * curve s‖ = r := by
  rw [norm_mul, norm_curve, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The pole of the Möbius map lies on the unit circle. -/
theorem one_add_ne_zero (h : ‖ζ‖ ≠ 1) : 1 + ζ ≠ 0 := fun h0 =>
  h (by rw [← norm_neg, neg_eq_of_add_eq_zero_left h0, norm_one])

/-- A circle round the origin is carried to a circle with centre on the real axis. -/
theorem range_pencil {r R c : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hR : 0 < R)
    (hc : c - 9 / 5 = r ^ 2 * (c + 9 / 5)) (hRc : R ^ 2 = c ^ 2 - 81 / 25) :
    (range fun s => pencil (r * curve s)) = Metric.sphere (c : ℂ) R := by
  ext z
  rw [mem_sphere_iff_norm]
  constructor
  · rintro ⟨s, rfl⟩
    have hn := norm_mul_curve hr.le s
    have h1 : 1 + (r : ℂ) * curve s ≠ 0 := one_add_ne_zero (by rwa [hn])
    have key := norm_pencil_add_sq h1 (-c)
    rw [hn, Complex.ofReal_neg, ← sub_eq_add_neg] at key
    have hpos := one_add_pos h1
    rw [hn] at hpos
    refine (sq_eq_sq₀ (norm_nonneg _) hR.le).1 (mul_right_cancel₀ hpos.ne' ?_)
    rw [key, hRc]
    linear_combination (-18 / 5 : ℝ) * hc
  · intro hz
    have hz2 : (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2 := by
      rw [← hz, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hz0 : 9 / 5 + z ≠ 0 := fun h0 => by
      have h1 : z = ((-9 / 5 : ℝ) : ℂ) := by
        push_cast
        linear_combination h0
      rw [h1, Complex.ofReal_re, Complex.ofReal_im, hRc] at hz2
      have : c = -9 / 5 := by linarith
      rw [this] at hc
      norm_num at hc
    have hnorm : ‖(9 / 5 - z) / (9 / 5 + z)‖ = r := by
      rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 hz0),
        ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
        mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      norm_num
      linear_combination (1 - r ^ 2) * (hz2 + hRc) + 2 * z.re * hc
    obtain ⟨s, hs⟩ := exists_curve_eq hr hnorm
    refine ⟨s, ?_⟩
    show pencil _ = z
    have h1 : 1 - (9 / 5 - z) / (9 / 5 + z) = 2 * z / (9 / 5 + z) := by
      rw [eq_div_iff hz0, sub_mul, div_mul_cancel₀ _ hz0]
      ring
    have h2 : 1 + (9 / 5 - z) / (9 / 5 + z) = 18 / 5 / (9 / 5 + z) := by
      rw [eq_div_iff hz0, add_mul, div_mul_cancel₀ _ hz0]
      ring
    rw [← hs, pencil, h1, h2, div_div_div_cancel_right₀ hz0]
    ring

end FurtherNotions.KirbySlide

end
