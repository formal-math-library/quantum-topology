import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Half discs as half-infinite strips

The map `stripEnd` identifies the half-infinite strip `[0, 1] × [0, ∞)` with the half disc of radius
`1 / π` about a boundary point of a half plane.

## Main results

* `Published2.StripEnd.injOn_stripEnd`: the map is injective on `[0, 1] × ℝ`.
* `Published2.StripEnd.setLIntegral_image_stripEnd`: the substitution rule for it.
-/

open MeasureTheory Real Set

noncomputable section

namespace Published2.StripEnd

/-- The map `(s, t) ↦ exp (-π t) / π * (sin (π s), -cos (π s))`, from the half-infinite strip
`[0, 1] × [0, ∞)` to the half disc of radius `1 / π`. -/
def stripEnd (x : ℝ × ℝ) : ℝ × ℝ :=
  (exp (-(π * x.2)) / π * sin (π * x.1), -(exp (-(π * x.2)) / π * cos (π * x.1)))

theorem radius_pos (x : ℝ × ℝ) : 0 < exp (-(π * x.2)) / π :=
  div_pos (exp_pos _) pi_pos

theorem pi_mul_radius_le {x : ℝ × ℝ} (h : 0 ≤ x.2) : π * (exp (-(π * x.2)) / π) ≤ 1 := by
  rw [mul_div_cancel₀ _ pi_ne_zero, exp_le_one_iff, neg_nonpos]
  exact mul_nonneg pi_pos.le h

theorem sq_add_sq_stripEnd (x : ℝ × ℝ) :
    (stripEnd x).1 ^ 2 + (stripEnd x).2 ^ 2 = (exp (-(π * x.2)) / π) ^ 2 := by
  rw [stripEnd, neg_sq, mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]

theorem stripEnd_fst_nonneg {x : ℝ × ℝ} (h : x.1 ∈ Icc 0 1) : 0 ≤ (stripEnd x).1 :=
  mul_nonneg (radius_pos x).le (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le h.1)
    (mul_le_of_le_one_right pi_pos.le h.2))

theorem injOn_stripEnd : InjOn stripEnd (Icc 0 1 ×ˢ univ) := by
  intro x hx y hy h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [stripEnd, neg_inj] at h1 h2
  have h3 : exp (-(π * x.2)) / π = exp (-(π * y.2)) / π := by
    refine (sq_eq_sq₀ (radius_pos x).le (radius_pos y).le).1 ?_
    rw [← sq_add_sq_stripEnd, ← sq_add_sq_stripEnd, h]
  rw [h3] at h2
  have h4 := injOn_cos ⟨mul_nonneg pi_pos.le hx.1.1, mul_le_of_le_one_right pi_pos.le hx.1.2⟩
    ⟨mul_nonneg pi_pos.le hy.1.1, mul_le_of_le_one_right pi_pos.le hy.1.2⟩
    (mul_left_cancel₀ (radius_pos y).ne' h2)
  exact Prod.ext (mul_left_cancel₀ pi_ne_zero h4)
    (mul_left_cancel₀ pi_ne_zero (neg_injective (exp_injective ((div_left_inj' pi_ne_zero).1 h3))))

theorem hasFDerivAt_stripEnd (x : ℝ × ℝ) :
    HasFDerivAt stripEnd (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![exp (-(π * x.2)) * cos (π * x.1), -(exp (-(π * x.2)) * sin (π * x.1));
        exp (-(π * x.2)) * sin (π * x.1), exp (-(π * x.2)) * cos (π * x.1)]).toContinuousLinearMap
      x := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => exp (-(π * x.2)) / π)
      (-exp (-(π * x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul π).neg.exp.mul_const π⁻¹).congr_fderiv ?_
    ext <;> simp
    field_simp
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul π).sin
  have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul π).cos
  refine ((h1.mul h2).prodMk (h1.mul h3).neg).congr_fderiv ?_
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have := pi_ne_zero
  ext <;> simp <;> field_simp

theorem measurableSet_image_stripEnd {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hA' : A ⊆ Icc 0 1 ×ˢ univ) : MeasurableSet (stripEnd '' A) :=
  measurable_image_of_fderivWithin hA (fun x _ => (hasFDerivAt_stripEnd x).hasFDerivWithinAt)
    (injOn_stripEnd.mono hA')

/-- The substitution rule for the end of a strip: the factor is `exp (-2 π t)`. -/
theorem setLIntegral_image_stripEnd {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hA' : A ⊆ Icc 0 1 ×ˢ univ) (f : ℝ × ℝ → ENNReal) :
    ∫⁻ x in stripEnd '' A, f x =
      ∫⁻ x in A, ENNReal.ofReal (exp (-(π * x.2)) ^ 2) * f (stripEnd x) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hA
    (fun x _ => (hasFDerivAt_stripEnd x).hasFDerivWithinAt) (injOn_stripEnd.mono hA')]
  refine lintegral_congr fun x => ?_
  have h : exp (-(π * x.2)) * cos (π * x.1) * (exp (-(π * x.2)) * cos (π * x.1)) -
      -(exp (-(π * x.2)) * sin (π * x.1)) * (exp (-(π * x.2)) * sin (π * x.1)) =
        exp (-(π * x.2)) ^ 2 := by
    linear_combination exp (-(π * x.2)) ^ 2 * sin_sq_add_cos_sq (π * x.1)
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of, h,
    abs_of_nonneg (sq_nonneg _)]

end Published2.StripEnd

end
