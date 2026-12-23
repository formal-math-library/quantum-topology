/-
The inverse stereographic projection of three-space, a map of degree one to the unit quaternions.
-/
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Canon.InstantonFloer.Closed.Connection
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Manifold.Orientation.Euclidean

/-!
# The inverse stereographic projection

* `InstantonFloer.Closed.euclideanFrameModel`: the coordinate frame of `ℝ³`, as an oriented frame.
* `InstantonFloer.Closed.stereo`: the map `x ↦ ((1 - |x|²) + 2 x) / (1 + |x|²)` of `ℝ³` to the
  unit quaternions, with the triple product `8 / (1 + |x|²)³` of its logarithmic derivatives.
* `InstantonFloer.Closed.integral_stereoDensity`: the integral of that function is `2π²`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Module MeasureTheory Filter Topology

noncomputable section

namespace InstantonFloer.Closed

/-- The coordinate fields of `ℝ³`. -/
def euclideanFields (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡 3) x :=
  (EuclideanSpace.basisFun (Fin 3) ℝ i : EuclideanSpace ℝ (Fin 3))

/-- The coordinate fields form a smooth frame. -/
theorem isLocalFrameOn_euclideanFields :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ euclideanFields univ where
  linearIndependent _ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
  generating _ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq.ge
  contMDiffOn i := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact contDiffOn_const

/-- The coordinate frame of `ℝ³`, as an oriented frame. -/
def euclideanFrameModel : OrientedFrame (Manifold.Orientation.euclidean 3) where
  toFun := euclideanFields
  isFrame := isLocalFrameOn_euclideanFields
  positive x := by
    rw [Basis.orientation_reindex]
    refine congrArg _ (congrArg Basis.orientation ?_)
    exact Basis.eq_of_apply_eq fun j =>
      (IsLocalFrameOn.toBasisAt_coe _ (mem_univ x) j).trans rfl

/-- The volume of the coordinate frame is Lebesgue measure. -/
theorem frameVolume_euclideanFrameModel :
    Manifold.frameVolume euclideanFrameModel.toFun =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  refine (Manifold.frameVolume_vectorSpace_const volume
    (fun i => EuclideanSpace.basisFun (Fin 3) ℝ i)).trans ?_
  rw [(EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped, inv_one, one_smul]

/-- The numerator `(1 - |x|²) + 2 x` of the inverse stereographic projection. -/
def stereoNum (x : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  (1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) • (1 : ℍ[ℝ]) + (2 * x 0) • SingularInstanton.imUnit 0 +
    (2 * x 1) • SingularInstanton.imUnit 1 + (2 * x 2) • SingularInstanton.imUnit 2

/-- The inverse stereographic projection of `ℝ³` to the unit quaternions. -/
def stereo (x : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹ • stereoNum x

/-- The density `8 / (1 + |x|²)³`. -/
def stereoDensity (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  8 / (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ 3

theorem one_add_sq_pos (x : EuclideanSpace ℝ (Fin 3)) :
    0 < 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by positivity

theorem imUnit_re (a : Fin 3) : (SingularInstanton.imUnit a).re = 0 := by
  fin_cases a <;> rfl

theorem imUnit_imI (a : Fin 3) : (SingularInstanton.imUnit a).imI = if a = 0 then 1 else 0 := by
  fin_cases a <;> rfl

theorem imUnit_imJ (a : Fin 3) : (SingularInstanton.imUnit a).imJ = if a = 1 then 1 else 0 := by
  fin_cases a <;> rfl

theorem imUnit_imK (a : Fin 3) : (SingularInstanton.imUnit a).imK = if a = 2 then 1 else 0 := by
  fin_cases a <;> rfl

/-- The projection is smooth. -/
theorem contDiff_stereo : ContDiff ℝ ∞ stereo := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hs : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
  unfold stereo stereoNum
  exact ((contDiff_const.add hs).inv fun x => (one_add_sq_pos x).ne').smul
    ((((contDiff_const.sub hs).smul contDiff_const).add
      ((contDiff_const.mul (hp 0)).smul contDiff_const)).add
      ((contDiff_const.mul (hp 1)).smul contDiff_const) |>.add
      ((contDiff_const.mul (hp 2)).smul contDiff_const))

/-- The projection has values of norm one. -/
theorem norm_stereo (x : EuclideanSpace ℝ (Fin 3)) : ‖stereo x‖ = 1 := by
  have h := (one_add_sq_pos x).ne'
  have e : Quaternion.normSq (stereo x) = 1 := by
    rw [Quaternion.normSq_def']
    simp [stereo, stereoNum, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
    field_simp
    ring
  rw [Quaternion.normSq_eq_norm_mul_self] at e
  nlinarith [norm_nonneg (stereo x)]

/-- The derivative along a coordinate. -/
theorem deriv_stereo (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanFrameModel.deriv a stereo x =
      (-(2 * x a) / (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ 2) • stereoNum x +
        (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹ •
          ((-(2 * x a)) • (1 : ℍ[ℝ]) + (2 : ℝ) • SingularInstanton.imUnit a) := by
  have hl : euclideanFrameModel.deriv a stereo x =
      lineDeriv ℝ stereo x (EuclideanSpace.single a 1) := by
    rw [((contDiff_stereo.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,
      ← EuclideanSpace.basisFun_apply]
    change mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) stereo x _ = _
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hl]
  refine HasLineDerivAt.lineDeriv ?_
  unfold HasLineDerivAt
  have hc : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single a (1 : ℝ)) i)
      (if i = a then 1 else 0) 0 := fun i => by
    have e : (fun t : ℝ => (x + t • EuclideanSpace.single a (1 : ℝ)) i) =
        fun t => x i + t * (if i = a then 1 else 0) := funext fun t => by simp
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = a then (1 : ℝ) else 0)).const_add (x i)
  have hs : HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single a (1 : ℝ)) 0 ^ 2 +
      (x + t • EuclideanSpace.single a (1 : ℝ)) 1 ^ 2 +
      (x + t • EuclideanSpace.single a (1 : ℝ)) 2 ^ 2) (2 * x a) 0 := by
    refine ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).congr_deriv ?_
    fin_cases a <;> simp
  have hn : HasDerivAt (fun t : ℝ => stereoNum (x + t • EuclideanSpace.single a (1 : ℝ)))
      ((-(2 * x a)) • (1 : ℍ[ℝ]) + (2 : ℝ) • SingularInstanton.imUnit a) 0 := by
    refine (((((hs.const_sub 1).smul_const (1 : ℍ[ℝ])).add
      (((hc 0).const_mul 2).smul_const (SingularInstanton.imUnit 0))).add
      (((hc 1).const_mul 2).smul_const (SingularInstanton.imUnit 1))).add
      (((hc 2).const_mul 2).smul_const (SingularInstanton.imUnit 2))).congr_deriv ?_
    fin_cases a <;> simp
  have h0 : (1 + ((x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) 0 ^ 2 +
      (x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) 1 ^ 2 +
      (x + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) 2 ^ 2)) ≠ 0 :=
    (one_add_sq_pos _).ne'
  refine (((hs.const_add 1).inv h0).smul hn).congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.inv_apply, neg_div]
  exact add_comm _ _

/-- The numerator of the logarithmic derivative along a coordinate. -/
def logNum (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  (2 * (1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))) • SingularInstanton.imUnit a +
    (4 * x a) • (x 0 • SingularInstanton.imUnit 0 + x 1 • SingularInstanton.imUnit 1 +
      x 2 • SingularInstanton.imUnit 2) +
    (4 * x (a + 1)) • SingularInstanton.imUnit (a + 2) -
    (4 * x (a + 2)) • SingularInstanton.imUnit (a + 1)

/-- The logarithmic derivative along a coordinate. -/
theorem logDeriv_stereo (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (stereo x)⁻¹ * euclideanFrameModel.deriv a stereo x =
      (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹ ^ 2 • logNum a x := by
  have h := (one_add_sq_pos x).ne'
  have hi : (stereo x)⁻¹ = star (stereo x) := by
    rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, norm_stereo]
    simp
  rw [hi, deriv_stereo, stereo, stereoNum, logNum]
  fin_cases a <;> ext <;>
    simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> field_simp <;> ring

/-- The triple product of the logarithmic derivatives is the density. -/
theorem tripleProduct_stereo (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪(stereo x)⁻¹ * euclideanFrameModel.deriv 0 stereo x,
      ((stereo x)⁻¹ * euclideanFrameModel.deriv 1 stereo x) *
        ((stereo x)⁻¹ * euclideanFrameModel.deriv 2 stereo x)⟫ = stereoDensity x := by
  have h := (one_add_sq_pos x).ne'
  rw [logDeriv_stereo, logDeriv_stereo, logDeriv_stereo, smul_mul_smul_comm, real_inner_smul_left,
    real_inner_smul_right, stereoDensity, Quaternion.inner_def]
  simp [logNum, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  field_simp
  ring

/-- The density has integral `2π²`. -/
theorem integral_stereoDensity :
    ∫ x : EuclideanSpace ℝ (Fin 3), stereoDensity x = 2 * Real.pi ^ 2 := by
  have e : stereoDensity = fun x : EuclideanSpace ℝ (Fin 3) =>
      (fun r : ℝ => 8 / (1 + r ^ 2) ^ 3) ‖x‖ := funext fun x => by
    simp [stereoDensity, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [e, integral_fun_norm_addHaar volume (fun r : ℝ => 8 / (1 + r ^ 2) ^ 3),
    finrank_euclideanSpace_fin]
  have hball : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1)) =
      Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  have hI : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • (8 / (1 + r ^ 2) ^ 3) = Real.pi / 2 - 0 := by
    have h1 : ∀ r ∈ Ici (0 : ℝ), HasDerivAt
        (fun r => Real.arctan r + (r ^ 3 - r) / (1 + r ^ 2) ^ 2)
        (r ^ (3 - 1) • (8 / (1 + r ^ 2) ^ 3)) r := fun r _ => by
      have hr : (1 + r ^ 2) ^ 2 ≠ 0 := by positivity
      refine ((Real.hasDerivAt_arctan r).add
        (((hasDerivAt_pow 3 r).sub (hasDerivAt_id r)).div
          (((hasDerivAt_pow 2 r).const_add 1).pow 2) hr)).congr_deriv ?_
      simp only [smul_eq_mul, Pi.sub_apply, Pi.pow_apply, id]
      field_simp
      ring
    have h2 : Tendsto (fun r : ℝ => Real.arctan r + (r ^ 3 - r) / (1 + r ^ 2) ^ 2) atTop
        (𝓝 (Real.pi / 2)) := by
      have ha : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
        tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
      have hb : Tendsto (fun r : ℝ => (r ^ 3 - r) / (1 + r ^ 2) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
          have : 0 ≤ r ^ 3 - r := by nlinarith [mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ r * r by positivity), mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ r by linarith)]
          positivity
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
      simpa using ha.add hb
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 (fun r _ => smul_nonneg (sq_nonneg r) (by positivity)) h2]
    simp
  rw [hball, hI]
  simp [nsmul_eq_mul]
  ring

end InstantonFloer.Closed
