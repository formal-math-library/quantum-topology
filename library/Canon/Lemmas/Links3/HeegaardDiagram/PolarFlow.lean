/-
The flow of the three-sphere from one pole to the other.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereCurve
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The polar flow of the three-sphere

The gradient of the last coordinate on the unit sphere of `ℝ⁴` runs from the south pole to the north
pole along the great circles.

## Main results

* `Published3.Links.PolarFlow.isMIntegralCurve_curve`: the trajectories.
* `Published3.Links.PolarFlow.tendsto_curve_atBot`,
  `Published3.Links.PolarFlow.tendsto_curve_atTop`: their ends.
* `Published3.Links.PolarFlow.range_curve`: the trajectories through `(± 1, 0, 0, 0)`.
-/

open Filter FloerAnalysis Metric Real Set Topology
open scoped Manifold

noncomputable section

namespace Published3.Links.PolarFlow

/-- The unit sphere of `ℝ⁴`. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The point of the sphere with the coordinates `a`, `0`, `0`, `b`. -/
def point (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : S3 :=
  ⟨!₂[a, 0, 0, b], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [Fin.sum_univ_four]
    linarith⟩

/-- The points depend continuously on the coordinates. -/
theorem tendsto_point {l : Filter ℝ} {f g : ℝ → ℝ} {h : ∀ t, f t ^ 2 + g t ^ 2 = 1} {a b : ℝ}
    {hab : a ^ 2 + b ^ 2 = 1} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun t => point (f t) (g t) (h t)) l (𝓝 (point a b hab)) := by
  refine tendsto_subtype_rng.2 (((PiLp.continuous_toLp 2 _).tendsto _).comp
    (tendsto_pi_nhds.2 fun i => ?_))
  fin_cases i
  exacts [hf, tendsto_const_nhds, tendsto_const_nhds, hg]

/-- The field of the sphere, in the coordinates of `ℝ⁴`. -/
def V (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(x 3 * x 0), -(x 3 * x 1), -(x 3 * x 2), 1 - x 3 ^ 2]

/-- The field is tangent to the sphere. -/
theorem inner_V (q : S3) :
    (q : EuclideanSpace ℝ (Fin 4)) 0 * V q 0 + (q : EuclideanSpace ℝ (Fin 4)) 1 * V q 1 +
      (q : EuclideanSpace ℝ (Fin 4)) 2 * V q 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 * V q 3 = 0 := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four q
  simp [V]
  linear_combination (-(q : EuclideanSpace ℝ (Fin 4)) 3) * h

/-- The field is continuous. -/
theorem continuous_V : Continuous V := by
  unfold V
  fun_prop

/-- The curve through `(s, 0, 0, 0)`, for `s = ± 1`. -/
def curve (s : ℝ) (hs : s ^ 2 = 1) (t : ℝ) : S3 :=
  point (s / cosh t) (tanh t) (by
    have h := cosh_pos t
    rw [tanh_eq_sinh_div_cosh, div_pow, div_pow, hs]
    field_simp
    linarith [cosh_sq t])

variable {s : ℝ} (hs : s ^ 2 = 1)

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt tanh (1 - tanh t ^ 2) t := by
  have h := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne'
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall tanh_eq_sinh_div_cosh)
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos t).ne']

/-- The hyperbolic cosine tends to infinity. -/
theorem tendsto_div_cosh (s : ℝ) : Tendsto (fun t => s / cosh t) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun t => ?_)
    (tendsto_exp_atTop.atTop_div_const two_pos))
  rw [cosh_eq]
  linarith [exp_pos (-t)]

/-- The hyperbolic tangent tends to one. -/
theorem tendsto_tanh : Tendsto tanh atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 - exp (-t) / cosh t) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have h1 := (tendsto_exp_neg_atTop_nhds_zero).mul (tendsto_div_cosh 1)
    simpa [div_eq_mul_inv] using h1
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  rw [tanh_eq_sinh_div_cosh, eq_div_iff (cosh_pos t).ne', sub_mul,
    div_mul_cancel₀ _ (cosh_pos t).ne', one_mul, ← cosh_sub_sinh]
  ring

/-- The curve is a trajectory. -/
theorem isMIntegralCurve_curve : IsMIntegralCurve (curve s hs) (SphereVectorField.field V) := by
  refine SphereVectorField.isMIntegralCurve_of_hasDerivAt inner_V continuous_V fun t => ?_
  have h0 : HasDerivAt (fun t => s / cosh t) (-(tanh t * (s / cosh t))) t := by
    refine ((hasDerivAt_const t s).div (hasDerivAt_cosh t) (cosh_pos t).ne').congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    field_simp [(cosh_pos t).ne']
    ring
  have h1 : HasDerivAt (fun t => ![s / cosh t, 0, 0, tanh t])
      ![-(tanh t * (s / cosh t)), 0, 0, 1 - tanh t ^ 2] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    exacts [h0, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_tanh t]
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    h1).congr_deriv ?_
  ext i
  fin_cases i <;> simp [V, curve, point]

/-- The trajectory starts on the equator. -/
theorem curve_zero : curve s hs 0 = point s 0 (by simpa using hs) := by
  simp [curve]

/-- The trajectory comes from the south pole. -/
theorem tendsto_curve_atBot : Tendsto (curve s hs) atBot (𝓝 (point 0 (-1) (by norm_num))) := by
  refine tendsto_point ?_ ?_
  · simpa [Function.comp_def] using (tendsto_div_cosh s).comp tendsto_neg_atBot_atTop
  · simpa [Function.comp_def] using (tendsto_tanh.comp tendsto_neg_atBot_atTop).neg

/-- The trajectory runs to the north pole. -/
theorem tendsto_curve_atTop : Tendsto (curve s hs) atTop (𝓝 (point 0 1 (by norm_num))) :=
  tendsto_point (tendsto_div_cosh s) tendsto_tanh

/-- The points of the trajectory. -/
theorem range_curve : range (curve s hs) = {x : S3 |
    0 < s * (x : EuclideanSpace ℝ (Fin 4)) 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, rfl, rfl⟩
    change 0 < s * (s / cosh t)
    rw [← mul_div_assoc, ← sq, hs]
    exact one_div_pos.2 (cosh_pos t)
  · rintro ⟨h0, h1, h2⟩
    have h := Manifold.sum_sq_of_mem_sphere_fin_four x
    rw [h1, h2] at h
    have h3 : 0 < (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 :=
      sq_pos_of_ne_zero (right_ne_zero_of_mul h0.ne')
    have h4 : (x : EuclideanSpace ℝ (Fin 4)) 3 ∈ Ioo (-1 : ℝ) 1 := by
      constructor <;> nlinarith
    refine ⟨artanh ((x : EuclideanSpace ℝ (Fin 4)) 3), Subtype.ext ?_⟩
    have h5 : √(1 - (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) =
        s * (x : EuclideanSpace ℝ (Fin 4)) 0 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) h0.le]
      linear_combination -(x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 * hs - h
    simp only [curve, point, tanh_artanh h4, cosh_artanh h4, h5]
    ext i
    fin_cases i
    · change s / (1 / (s * (x : EuclideanSpace ℝ (Fin 4)) 0)) = (x : EuclideanSpace ℝ (Fin 4)) 0
      rw [div_div_eq_mul_div, div_one]
      linear_combination (x : EuclideanSpace ℝ (Fin 4)) 0 * hs
    · simp [h1]
    · simp [h2]
    · simp

end Published3.Links.PolarFlow
