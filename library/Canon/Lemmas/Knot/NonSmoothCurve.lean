/-
A closed curve in Euclidean 3-space that is continuously differentiable, injective and immersed,
but not twice continuously differentiable.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A closed embedded curve that is `C¹` and not `C²`

The curve `Knot.roughCircle : t ↦ (cos t, sin t, sin t * |sin t|)` lies over the unit circle of the
plane `z = 0`.  It has period `2π`, is injective modulo its period, is continuously differentiable
with nowhere vanishing velocity, and is not twice continuously differentiable: the derivative
`2 |sin t| cos t` of its height has different one-sided derivatives at `t = 0`.  It separates the
smooth closed curves from the merely continuously differentiable ones.
-/

open scoped Topology ContDiff
open Set

noncomputable section

namespace Knot

/-- The function `y ↦ y |y|` is differentiable everywhere, with derivative `2 |x|` at `x`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : HasDerivAt (fun y : ℝ => y * |y|) (1 * |x| + x * -1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_abs_neg hx)
    exact h.congr_deriv (by rw [abs_of_neg hx]; ring)
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h₁ : (fun h : ℝ => |h|) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (continuous_abs.tendsto (0 : ℝ))
    simpa using (Asymptotics.isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul_isLittleO h₁
  · have h : HasDerivAt (fun y : ℝ => y * |y|) (1 * |x| + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_abs_pos hx)
    exact h.congr_deriv (by rw [abs_of_pos hx]; ring)

/-- The height function `t ↦ sin t * |sin t|` of the curve `Knot.roughCircle`. -/
def roughHeight (t : ℝ) : ℝ := Real.sin t * |Real.sin t|

/-- The derivative of the height function is `2 |sin t| cos t`. -/
theorem hasDerivAt_roughHeight (t : ℝ) :
    HasDerivAt roughHeight (2 * |Real.sin t| * Real.cos t) t :=
  (hasDerivAt_mul_abs (Real.sin t)).comp t (Real.hasDerivAt_sin t)

/-- The derivative of the height function, as a function. -/
theorem deriv_roughHeight : deriv roughHeight = fun t => 2 * |Real.sin t| * Real.cos t :=
  funext fun t => (hasDerivAt_roughHeight t).deriv

/-- The height function is continuously differentiable. -/
theorem contDiff_one_roughHeight : ContDiff ℝ 1 roughHeight := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_roughHeight t).differentiableAt, ?_⟩
  rw [deriv_roughHeight]
  fun_prop

/-- The derivative of the height function is not differentiable at `0`: its one-sided derivatives
there are `2` and `-2`. -/
theorem not_differentiableAt_deriv_roughHeight : ¬ DifferentiableAt ℝ (deriv roughHeight) 0 := by
  intro h
  rw [deriv_roughHeight] at h
  have hd := h.hasDerivAt
  set d := deriv (fun t => 2 * |Real.sin t| * Real.cos t) 0 with hdef
  -- on the right of `0` the function is `2 sin t cos t`
  have hpos : HasDerivWithinAt (fun t => 2 * |Real.sin t| * Real.cos t) 2 (Ici 0) 0 := by
    have h₁ : HasDerivAt (fun t => 2 * Real.sin t * Real.cos t) 2 0 := by
      have h₀ : HasDerivAt (fun t => 2 * Real.sin t * Real.cos t)
          (2 * Real.cos 0 * Real.cos 0 + 2 * Real.sin 0 * -Real.sin 0) 0 :=
        ((Real.hasDerivAt_sin 0).const_mul 2).mul (Real.hasDerivAt_cos 0)
      exact h₀.congr_deriv (by simp)
    refine h₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds Real.pi_pos)] with t ht
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2.le)]
  -- on the left of `0` the function is `-2 sin t cos t`
  have hneg : HasDerivWithinAt (fun t => 2 * |Real.sin t| * Real.cos t) (-2) (Iic 0) 0 := by
    have h₁ : HasDerivAt (fun t => 2 * -Real.sin t * Real.cos t) (-2) 0 := by
      have h₀ : HasDerivAt (fun t => 2 * -Real.sin t * Real.cos t)
          (2 * -Real.cos 0 * Real.cos 0 + 2 * -Real.sin 0 * -Real.sin 0) 0 :=
        (((Real.hasDerivAt_sin 0).neg).const_mul 2).mul (Real.hasDerivAt_cos 0)
      exact h₀.congr_deriv (by simp)
    refine h₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [inter_mem_nhdsWithin (Iic (0 : ℝ)) (Ioi_mem_nhds (neg_lt_zero.2 Real.pi_pos))]
      with t ht
    rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.1 ht.2.le)]
  have e₁ : d = 2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hpos
  have e₂ : d = -2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hneg
  linarith

/-- The height function is not twice continuously differentiable. -/
theorem not_contDiff_two_roughHeight : ¬ ContDiff ℝ 2 roughHeight := by
  intro h
  have h₂ : ContDiff ℝ (1 + 1) roughHeight := by
    rw [one_add_one_eq_two]
    exact h
  have h₁ : ContDiff ℝ 1 (deriv roughHeight) := (contDiff_succ_iff_deriv.1 h₂).2.2
  exact not_differentiableAt_deriv_roughHeight ((h₁.differentiable (by norm_num)) 0)

/-- The closed curve `t ↦ (cos t, sin t, sin t * |sin t|)` in Euclidean 3-space. -/
def roughCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin t, roughHeight t]

/-- The curve is continuously differentiable. -/
theorem contDiff_one_roughCircle : ContDiff ℝ 1 roughCircle := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_one_roughHeight

/-- The curve is not twice continuously differentiable. -/
theorem not_contDiff_two_roughCircle : ¬ ContDiff ℝ 2 roughCircle := by
  intro h
  exact not_contDiff_two_roughHeight ((contDiff_euclidean.1 h) 2)

/-- The curve is not smooth. -/
theorem not_contDiff_roughCircle : ¬ ContDiff ℝ ∞ roughCircle := fun h =>
  not_contDiff_two_roughCircle (h.of_le (WithTop.coe_le_coe.2 le_top))

/-- The curve has period `2π`. -/
theorem periodic_roughCircle : Function.Periodic roughCircle (2 * Real.pi) := by
  intro t
  simp only [roughCircle, roughHeight, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the curve. -/
theorem hasDerivAt_roughCircle (t : ℝ) :
    HasDerivAt roughCircle
      (!₂[-Real.sin t, Real.cos t, 2 * |Real.sin t| * Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_roughHeight t

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_roughCircle_ne_zero (t : ℝ) : deriv roughCircle t ≠ 0 := by
  rw [(hasDerivAt_roughCircle t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- The curve is injective modulo its period. -/
theorem roughCircle_injective {s t : ℝ} (h : roughCircle s = roughCircle t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1

end Knot
