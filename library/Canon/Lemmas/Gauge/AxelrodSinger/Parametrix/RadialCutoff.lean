/-
The flux of the inverse radius of an inner product on three-space through a smoothed sphere.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Basic
import Canon.Lemmas.Plumbing.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A smoothed ball of an inner product

The profile `h` is `1` up to `1` and `0` from `2` on.  For an inner product on three-space with
matrix `g` and radius `r` the integral of `-2 h'(r ^ 2) / r` is `4π / √(det g)`: a linear change of
variables makes the inner product standard, and then it is the radial integral of the derivative
of `-h (t ^ 2)`.

## Main definitions

* `Gauge.AxelrodSinger.Parametrix.profile`: the profile.

## Main results

* `Gauge.AxelrodSinger.Parametrix.det_pos_of_isFrozenMetric`: the determinant is positive.
* `Gauge.AxelrodSinger.Parametrix.integral_profile_deriv_div_radius`: the integral.
-/

open Set Filter MeasureTheory Metric Matrix Gauge.Symbol
open scoped ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

/-- A smooth function on the line that is `1` up to `1` and `0` from `2` on. -/
def profile (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The profile is one up to one. -/
theorem profile_of_le {s : ℝ} (hs : s ≤ 1) : profile s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile vanishes from two on. -/
theorem profile_of_ge {s : ℝ} (hs : 2 ≤ s) : profile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The profile lies between zero and one. -/
theorem abs_one_sub_profile_le (s : ℝ) : |1 - profile s| ≤ 1 := by
  rw [abs_le, profile]
  constructor <;> linarith [Real.smoothTransition.nonneg (2 - s), Real.smoothTransition.le_one (2 - s)]

/-- The derivative of the profile vanishes below one. -/
theorem deriv_profile_of_lt {s : ℝ} (hs : s < 1) : deriv profile s = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (1 : ℝ))
    (eventually_of_mem (Iio_mem_nhds hs) fun t ht => profile_of_le (le_of_lt ht))]
  exact deriv_const _ _

/-- The derivative of the profile vanishes above two. -/
theorem deriv_profile_of_gt {s : ℝ} (hs : 2 < s) : deriv profile s = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ))
    (eventually_of_mem (Ioi_mem_nhds hs) fun t ht => profile_of_ge (le_of_lt ht))]
  exact deriv_const _ _

/-- The radial integral. -/
theorem integral_Ioi_profile :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * (-2 * deriv profile (t ^ 2) / t) = 1 := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -profile (t ^ 2))
      (-2 * t * deriv profile (t ^ 2)) t := fun t _ => by
    have h := (((contDiff_profile.differentiable (by simp)).differentiableAt (x := t ^ 2))
      |>.hasDerivAt.comp t (hasDerivAt_pow 2 t)).neg
    exact h.congr_deriv (by push_cast; ring)
  have hint : IntegrableOn (fun t => -2 * t * deriv profile (t ^ 2)) (Ioi 0) := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).integrableOn
    · exact (continuous_const.mul continuous_id).mul
        ((contDiff_profile.continuous_deriv (by simp)).comp (continuous_pow 2))
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) fun t ht => ?_
      rw [mem_closedBall, Real.dist_eq, sub_zero, not_le] at ht
      rw [deriv_profile_of_gt (by nlinarith [sq_abs t]), mul_zero]
  have hlim : Tendsto (fun t : ℝ => -profile (t ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 2).mono fun t ht => by
      simp [profile_of_ge (show (2 : ℝ) ≤ t ^ 2 by nlinarith)]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t (ht : 0 < t) => show _ = -2 * t * deriv profile (t ^ 2) by field_simp),
    integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  simp [profile_of_le]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set Y}
  {g G : Y → Fin 3 → Fin 3 → ℝ}

/-- The matrix of an inner product is positive definite. -/
theorem posDef_of_isFrozenMetric (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U) :
    (Matrix.of (g y)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2
    ⟨Matrix.IsHermitian.ext fun i j => by simp [hg.symm y hy j i], fun x hx => ?_⟩
  have h := hg.pos y hy (WithLp.toLp 2 x)
    (fun h0 => hx (by simpa using congrArg WithLp.ofLp h0))
  refine lt_of_lt_of_eq h ?_
  simp only [star_trivial, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The determinant of an inner product is positive. -/
theorem det_pos_of_isFrozenMetric (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U) :
    0 < (Matrix.of (g y)).det :=
  (posDef_of_isFrozenMetric hg hy).det_pos

/-- **The flux of the inverse radius through the smoothed sphere.** -/
theorem integral_profile_deriv_div_radius (hg : IsFrozenMetric U g G) {y : Y} (hy : y ∈ U) :
    ∫ w : EuclideanSpace ℝ (Fin 3), -2 * deriv profile (pairing g y w w) / radius g y w =
      4 * Real.pi / √(Matrix.of (g y)).det := by
  obtain ⟨B, hB, hA⟩ := Plumbing.exists_eq_transpose_mul_self (posDef_of_isFrozenMetric hg hy)
  set T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := Matrix.toEuclideanLin B
    with hT
  have hdet : LinearMap.det T = B.det := by
    rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hdet0 : LinearMap.det T ≠ 0 := by rw [hdet]; exact hB.ne_zero
  have hq : ∀ w, pairing g y w w = ‖T w‖ ^ 2 := fun w => by
    have h1 : pairing g y w w = WithLp.ofLp w ⬝ᵥ Matrix.of (g y) *ᵥ WithLp.ofLp w := by
      simp only [pairing, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hA, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [dotProduct, hT, Matrix.toLpLin_apply, pow_two]
  have habs : |B.det|⁻¹ = (√(Matrix.of (g y)).det)⁻¹ := by
    rw [hA, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  set f : ℝ → ℝ := fun t => -2 * deriv profile (t ^ 2) / t with hf
  have hmeas : MeasurableEmbedding T :=
    (LinearMap.toContinuousLinearMap T).continuous.measurableEmbedding
      ((Module.End.isUnit_iff T).1
        ((LinearMap.isUnit_iff_isUnit_det T).2 (isUnit_iff_ne_zero.2 hdet0))).1
  calc ∫ w : EuclideanSpace ℝ (Fin 3), -2 * deriv profile (pairing g y w w) / radius g y w
      = ∫ w, f ‖T w‖ := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hf, radius, hq, Real.sqrt_sq (norm_nonneg _)]
    _ = ∫ v, f ‖v‖ ∂(Measure.map T volume) := (hmeas.integral_map fun v => f ‖v‖).symm
    _ = |B.det|⁻¹ * ∫ v : EuclideanSpace ℝ (Fin 3), f ‖v‖ := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0, integral_smul_measure,
          ENNReal.toReal_ofReal (abs_nonneg _), hdet, abs_inv, smul_eq_mul]
    _ = |B.det|⁻¹ * (4 * Real.pi) := by
        rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
        simp only [show (3 : ℕ) - 1 = 2 from rfl, smul_eq_mul, hf, integral_Ioi_profile, mul_one,
          measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
          one_mul]
        rw [ENNReal.toReal_ofReal (by positivity)]
        simp only [nsmul_eq_mul]
        push_cast
        ring
    _ = _ := by rw [habs]; ring

end Gauge.AxelrodSinger.Parametrix
