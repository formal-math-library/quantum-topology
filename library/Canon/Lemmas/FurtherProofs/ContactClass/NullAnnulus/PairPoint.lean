/-
The coordinate in which the angle of the pair function is that of the plane.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairBook

/-!
# The coordinate between two zeros

The point `ζ = pairPoint m` has `(ζ + i) / (ζ - i) = m`.  Near the zeros the angle of the pair
function at `ζ` is that of `m`, and on the ray of angle `ψ` the point stays in a disc.

## Main results

* `FurtherProofs.ContactClass.pairPoint_add_I`: the equation of the point.
* `FurtherProofs.ContactClass.pairPoint_injOn`: it is determined by its point.
* `FurtherProofs.ContactClass.pairFunction_pairPoint`: the pair function.
* `FurtherProofs.ContactClass.norm_pairPoint_le`: the norm on a ray.
-/

open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {m m' : ℂ} {c r ψ : ℝ}

/-- The distance to the zero `i`. -/
theorem pairPoint_sub_I (h : m ≠ 1) : pairPoint m - Complex.I = 2 * Complex.I / (m - 1) := by
  rw [pairPoint, div_sub' (sub_ne_zero.2 h)]
  congr 1
  ring

/-- The point is not the zero `i`. -/
theorem pairPoint_ne_I (h : m ≠ 1) : pairPoint m ≠ Complex.I := fun h0 => by
  have h1 := pairPoint_sub_I h
  rw [h0, sub_self, eq_comm, div_eq_zero_iff, or_iff_left (sub_ne_zero.2 h)] at h1
  simp at h1

/-- The equation of the point. -/
theorem pairPoint_add_I (h : m ≠ 1) :
    pairPoint m + Complex.I = m * (pairPoint m - Complex.I) := by
  rw [pairPoint_sub_I h, pairPoint, div_add' _ _ _ (sub_ne_zero.2 h), mul_div_assoc']
  congr 1
  ring

/-- The coordinate is determined by the point. -/
theorem pairPoint_injOn : Set.InjOn pairPoint {1}ᶜ := fun m hm m' hm' h => by
  have h1 := pairPoint_add_I hm
  rw [h, pairPoint_add_I hm'] at h1
  exact (mul_right_cancel₀ (sub_ne_zero.2 (pairPoint_ne_I hm')) h1).symm

/-- The points of inverse coordinates are opposite. -/
theorem pairPoint_inv (h : m ≠ 0) : pairPoint m⁻¹ = -pairPoint m := by
  rw [pairPoint, show m⁻¹ + 1 = m⁻¹ * (m + 1) by field_simp; exact add_comm _ _,
    show m⁻¹ - 1 = m⁻¹ * -(m - 1) by field_simp; ring, mul_left_comm,
    mul_div_mul_left _ _ (inv_ne_zero h), div_neg, pairPoint]

/-- The derivative of the point. -/
theorem hasDerivAt_pairPoint (h : m ≠ 1) :
    HasDerivAt pairPoint (-2 * Complex.I / (m - 1) ^ 2) m :=
  ((((hasDerivAt_id' m).add_const 1).const_mul Complex.I).fun_div
    ((hasDerivAt_id' m).sub_const 1) (sub_ne_zero.2 h)).congr_deriv (by ring)

/-- The point depends smoothly on the coordinate. -/
theorem contDiffAt_pairPoint (h : m ≠ 1) : ContDiffAt ℝ ∞ pairPoint m :=
  ((contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)).div
    (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.2 h)).restrict_scalars ℝ (𝕜' := ℂ)

/-- The pair function near the zeros. -/
theorem pairFunction_eq {ζ : ℂ} (h : ‖ζ‖ ≤ 4) :
    pairFunction ζ = (ζ + Complex.I) * conj (ζ - Complex.I) := by
  have h1 : Real.smoothTransition (5 - ‖ζ‖ ^ 2 / 4) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ζ])
  rw [pairFunction, h1, Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-- The pair function in the coordinate. -/
theorem pairFunction_pairPoint (h : m ≠ 1) (h4 : ‖pairPoint m‖ ≤ 4) :
    pairFunction (pairPoint m) = (‖pairPoint m - Complex.I‖ ^ 2 : ℝ) * m := by
  rw [pairFunction_eq h4, pairPoint_add_I h, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    mul_comm]

/-- On the ray of angle `ψ` the point stays in a disc. -/
theorem norm_pairPoint_le (hr : 0 ≤ r) (hc : 1 ≤ c) (h : (c ^ 2 + 1) * Real.cos ψ ≤ c ^ 2 - 1) :
    ‖pairPoint (r * Complex.exp (ψ * Complex.I))‖ ≤ c := by
  have h1 : ∀ ε : ℝ, ‖(r : ℂ) * Complex.exp (ψ * Complex.I) + ε‖ ^ 2 =
      r ^ 2 + 2 * r * ε * Real.cos ψ + ε ^ 2 := fun ε => by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq ψ
  have h2 := h1 1
  have h3 := h1 (-1)
  rw [pairPoint, norm_div, norm_mul, Complex.norm_I, one_mul]
  refine div_le_of_le_mul₀ (norm_nonneg _) (zero_le_one.trans hc) (abs_le_of_sq_le_sq' ?_ ?_).2
  · push_cast at h2 h3
    rw [← sub_eq_add_neg] at h3
    rw [mul_pow, h2, h3]
    nlinarith [mul_le_mul_of_nonneg_left h hr,
      mul_nonneg (sub_nonneg.2 (one_le_pow₀ hc : 1 ≤ c ^ 2)) (sq_nonneg (r - 1))]
  · positivity

end FurtherProofs.ContactClass
