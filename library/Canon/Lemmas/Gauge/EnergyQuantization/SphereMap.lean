/-
The pairing of a cut-off with the cubic form of a map to SU(2).
-/
import Canon.Lemmas.Gauge.EnergyQuantization.ChernSimons
import Canon.Lemmas.Gauge.QuaternionMatrix
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The degree of a map to `SU(2)`

Let `u` be a map to `SU(2)`, the unit quaternions, defined off a closed set `C` in an open subset
of `ℝ⁴`, and let `χ` be a cut-off equal to one near `C`.  The integral of `dχ ∧ tr (du u⁻¹)³` is
`24 π²` times an integer: it is twelve times the Jacobian integral of the map `(1 - χ) u` into the
four-ball, up to an exact form.

## Main results

* `Gauge.EnergyQuantization.exists_int_setIntegral_cubicPairing`: the integrality.
-/

open MeasureTheory Set Filter Metric Module
open scoped ContDiff Topology Quaternion Matrix.Norms.L2Operator Real

noncomputable section

namespace Gauge.EnergyQuantization

open CurvatureEstimates (Space basisVec pd)

/-- The real part of the trace of a complex `2 × 2` matrix. -/
def traceRe : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Complex.reCLM.toLinearMap ∘ₗ Matrix.traceLinearMap (Fin 2) ℝ ℂ)

/-- The real part of the trace, evaluated. -/
theorem traceRe_apply (X : Matrix (Fin 2) (Fin 2) ℂ) : traceRe X = X.trace.re :=
  rfl

/-- The real part of the trace is cyclic. -/
theorem traceRe_mul_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : traceRe (X * Y) = traceRe (Y * X) := by
  rw [traceRe_apply, traceRe_apply, Matrix.trace_mul_comm]

/-- The real part of the trace of the matrix of a quaternion is twice its real part. -/
theorem traceRe_toMatrix (q : ℍ[ℝ]) : traceRe (Quaternion.toMatrix q) = 2 * q.re := by
  rw [traceRe_apply, Quaternion.trace_toMatrix, Complex.ofReal_re]

/-- The coordinates of a quaternion. -/
def quaternionCoords : ℍ[ℝ] →L[ℝ] Space 4 :=
  (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] Space 4)

/-- The coordinates of a quaternion, evaluated. -/
theorem quaternionCoords_apply (q : ℍ[ℝ]) (i : Fin 4) :
    quaternionCoords q i = ![q.re, q.imI, q.imJ, q.imK] i :=
  rfl

/-- The determinant of a `4 × 4` matrix as an antisymmetrised product. -/
theorem det_eq_alt4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det = alt4 fun i j k l => A 0 i * A 1 j * A 2 k * A 3 l := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, alt4, alt3]
  ring

/-- The matrix of `x ↦ x q` in the coordinates. -/
def rightMulMatrix (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q.re, -q.imI, -q.imJ, -q.imK; q.imI, q.re, q.imK, -q.imJ; q.imJ, -q.imK, q.re, q.imI;
    q.imK, q.imJ, -q.imI, q.re]

/-- Multiplication by a unit quaternion has determinant one. -/
theorem det_rightMulMatrix {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : (rightMulMatrix q).det = 1 := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  rw [det_eq_alt4]
  simp [rightMulMatrix, alt4, alt3]
  linear_combination (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 + 1) * h

/-- The cubic expression of imaginary quaternions is a determinant: the identity at a point, for
`p = dσ` and the logarithmic derivatives `r`. -/
theorem det_smul_coords (σ : ℝ) (p : Fin 4 → ℝ) (r : Fin 4 → ℍ[ℝ]) (hr : ∀ j, (r j).re = 0) :
    (Matrix.of fun i j => quaternionCoords ((p j : ℍ[ℝ]) + σ • r j) i).det =
      σ ^ 3 * (-1 / 12) * alt4 fun i j k l => p i * (2 * (r j * r k * r l).re) := by
  rw [det_eq_alt4]
  simp [quaternionCoords_apply, alt4, alt3, hr]
  ring

/-- The product of a quaternion with a unit quaternion in the coordinates. -/
theorem coords_mul (x q : ℍ[ℝ]) (i : Fin 4) :
    quaternionCoords (x * q) i = ∑ j, rightMulMatrix q i j * quaternionCoords x j := by
  fin_cases i <;>
    simp [quaternionCoords_apply, rightMulMatrix, Fin.sum_univ_four] <;> ring

variable {W : Set (Space 4)} {u : Space 4 → Matrix (Fin 2) (Fin 2) ℂ} {χ : Space 4 → ℝ}
  {q : Space 4 → ℍ[ℝ]}

/-- The logarithmic derivatives of a map to the unit quaternions are imaginary. -/
theorem re_pd_mul_star (hW : IsOpen W) (hq : ContDiffOn ℝ ∞ q W) (hq1 : ∀ x ∈ W, ‖q x‖ = 1)
    {x : Space 4} (hx : x ∈ W) (i : Fin 4) : (pd i q x * star (q x)).re = 0 := by
  have hd : DifferentiableAt ℝ q x := (hq.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have h1 : (fun y => ‖q y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    (hW.eventually_mem hx).mono fun y hy => by simp [hq1 y hy]
  have h2 := hd.hasFDerivAt.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq h1)
  have h3 := DFunLike.congr_fun h2 (basisVec i)
  simp at h3
  rw [← Quaternion.inner_def, real_inner_comm]
  exact h3

/-- The cubic pairing of a map to `SU(2)` in terms of the quaternion. -/
theorem cubicPairing_toMatrix (hW : IsOpen W) (hq : ContDiffOn ℝ ∞ q W)
    (hqu : ∀ x ∈ W, Quaternion.toMatrix (q x) = u x) {x : Space 4} (hx : x ∈ W) :
    cubicPairing traceRe χ u x = alt4 fun i j k l => pd i χ x *
      (2 * (pd j q x * star (q x) * (pd k q x * star (q x)) * (pd l q x * star (q x))).re) := by
  have hd : DifferentiableAt ℝ q x := (hq.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hρ : ∀ j, rightDeriv u j x = Quaternion.toMatrix (pd j q x * star (q x)) := fun j => by
    have he : u =ᶠ[𝓝 x] fun y => Quaternion.toMatrixCLM (q y) :=
      (hW.eventually_mem hx).mono fun y hy => (hqu y hy).symm
    rw [map_mul, Quaternion.toMatrix_star, hqu x hx]
    show pd j u x * star (u x) = _
    rw [show pd j u x = pd j (fun y => Quaternion.toMatrixCLM (q y)) x by
      simp only [pd, he.fderiv_eq], pd_clm _ hd]
    rfl
  simp only [cubicPairing, hρ, ← map_mul, traceRe_toMatrix]

/-- The Jacobian determinant of `σ q` for a map `q` to the unit quaternions. -/
theorem det_fderiv_smul_coords (hW : IsOpen W) (hq : ContDiffOn ℝ ∞ q W)
    (hq1 : ∀ x ∈ W, ‖q x‖ = 1) (hqu : ∀ x ∈ W, Quaternion.toMatrix (q x) = u x)
    (hχ : ContDiff ℝ ∞ χ) {x : Space 4} (hx : x ∈ W) :
    (fderiv ℝ (fun y => (1 - χ y) • quaternionCoords (q y)) x).det =
      (1 - χ x) ^ 3 / 12 * cubicPairing traceRe χ u x := by
  have hd : DifferentiableAt ℝ q x := (hq.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hχd : DifferentiableAt ℝ (fun y => 1 - χ y) x :=
    ((differentiableAt_const _).sub (hχ.differentiable (by simp) x) :)
  set L := fderiv ℝ (fun y => (1 - χ y) • quaternionCoords (q y)) x
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hcol : ∀ j, L (basisVec j) = quaternionCoords
      (((-pd j χ x : ℝ) : ℍ[ℝ]) * q x + (1 - χ x) • pd j q x) := fun j => by
    have hQ : DifferentiableAt ℝ (fun y => quaternionCoords (q y)) x :=
      quaternionCoords.differentiableAt.comp x hd
    simp only [L, fderiv_fun_smul hχd hQ, fderiv_const_sub]
    rw [map_add, map_smul, Quaternion.coe_mul_eq_smul, map_smul,
      show pd j q x = pd j q x from rfl, ← pd_clm quaternionCoords hd j]
    simp [pd, add_comm]
  have hρ : ∀ j, pd j q x = pd j q x * star (q x) * q x := fun j => by
    rw [mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq1 x hx, one_mul,
      Quaternion.coe_one, mul_one]
  have hmat : LinearMap.toMatrix b b (L : Space 4 →ₗ[ℝ] Space 4) = rightMulMatrix (q x) *
      Matrix.of fun i j => quaternionCoords
        (((-pd j χ x : ℝ) : ℍ[ℝ]) + (1 - χ x) • (pd j q x * star (q x))) i := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mul_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      Matrix.of_apply]
    rw [← coords_mul, add_mul, smul_mul_assoc, ← hρ j, ← hcol j]
  rw [show L.det = LinearMap.det (L : Space 4 →ₗ[ℝ] Space 4) from rfl,
    ← LinearMap.det_toMatrix b, hmat, Matrix.det_mul, det_rightMulMatrix (hq1 x hx), one_mul,
    det_smul_coords _ _ _ fun j => re_pd_mul_star hW hq hq1 hx j,
    cubicPairing_toMatrix hW hq hqu hx]
  simp only [alt4, alt3]
  ring

/-- The radial bump of the squared norm. -/
def radialBump (t : ℝ) : ℝ :=
  Real.smoothTransition (1 - 2 * t)

/-- The moment `∫₀^t η(s²) s³` of the radial bump. -/
def bumpMoment (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, radialBump (s ^ 2) * s ^ 3

/-- The radial bump is smooth. -/
theorem contDiff_radialBump : ContDiff ℝ ∞ radialBump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The radial bump vanishes beyond one half. -/
theorem radialBump_eq_zero {t : ℝ} (h : 1 / 2 ≤ t) : radialBump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The moment is a primitive. -/
theorem hasDerivAt_bumpMoment (t : ℝ) :
    HasDerivAt bumpMoment (radialBump (t ^ 2) * t ^ 3) t := by
  have hc : Continuous fun s : ℝ => radialBump (s ^ 2) * s ^ 3 :=
    (contDiff_radialBump.continuous.comp (continuous_pow 2)).mul (continuous_pow 3)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The moment is smooth. -/
theorem contDiff_bumpMoment : ContDiff ℝ ∞ bumpMoment := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_bumpMoment t).differentiableAt, ?_⟩
  rw [show deriv bumpMoment = fun t => radialBump (t ^ 2) * t ^ 3 from
    funext fun t => (hasDerivAt_bumpMoment t).deriv]
  exact (contDiff_radialBump.comp (contDiff_id.pow 2)).mul (contDiff_id.pow 3)

/-- The total moment is positive. -/
theorem bumpMoment_one_pos : 0 < bumpMoment 1 := by
  have hc : Continuous fun s : ℝ => radialBump (s ^ 2) * s ^ 3 :=
    (contDiff_radialBump.continuous.comp (continuous_pow 2)).mul (continuous_pow 3)
  refine intervalIntegral.integral_pos one_pos hc.continuousOn
    (fun s hs => mul_nonneg (Real.smoothTransition.nonneg _) (pow_nonneg hs.1.le _))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos ?_ (by norm_num)⟩
  exact Real.smoothTransition.pos_of_pos (by norm_num)

/-- The integral of the radial bump over `ℝ⁴` is `2π²` times the moment. -/
theorem integral_radialBump :
    ∫ y : Space 4, radialBump (‖y‖ ^ 2) = 2 * π ^ 2 * bumpMoment 1 := by
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure (Space 4)))
    fun r => radialBump (r ^ 2)]
  have hv : (volume : Measure (Space 4)).real (ball 0 1) = π ^ 2 / 2 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    simp [ENNReal.toReal_ofReal, Nat.factorial, show (0 : ℝ) ≤ π ^ 2 / 2 by positivity]
  have hI : ∫ y in Ioi (0 : ℝ), y ^ (finrank ℝ (Space 4) - 1) • radialBump (y ^ 2) =
      bumpMoment 1 := by
    rw [finrank_euclideanSpace_fin, bumpMoment,
      intervalIntegral.integral_of_le zero_le_one]
    simp only [smul_eq_mul, show 4 - 1 = 3 from rfl, mul_comm]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun y hy => ?_).trans rfl
    have : 1 < y := not_le.1 fun h => hy.2 ⟨hy.1, h⟩
    simp [radialBump_eq_zero (show 1 / 2 ≤ y ^ 2 by nlinarith)]
  rw [hv, hI, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **Integrality of the cubic pairing.**  For a map to `SU(2)` off a closed subset `C` of `U` and
a cut-off equal to one near `C` with compact support in `U`. -/
theorem exists_int_setIntegral_cubicPairing {U C : Set (Space 4)} (hU : IsOpen U)
    (hC : IsClosed C) (hu : ContDiffOn ℝ ∞ u (U \ C))
    (huG : ∀ x ∈ U \ C, u x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hone : ∀ x ∈ C, χ =ᶠ[𝓝 x] fun _ => 1) :
    ∃ k : ℤ, ∫ x in U \ C, cubicPairing traceRe χ u x = 24 * π ^ 2 * k := by
  classical
  have hW : IsOpen (U \ C) := hU.sdiff hC
  -- the quaternion of `u`
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (Quaternion.toMatrix.toLinearMap : ℍ[ℝ] →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (LinearMap.ker_eq_bot.2 Quaternion.toMatrix_injective)
  set q : Space 4 → ℍ[ℝ] := fun x => LinearMap.toContinuousLinearMap L (u x)
  have hq : ContDiffOn ℝ ∞ q (U \ C) :=
    (LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn hu
  have hval : ∀ x ∈ U \ C, ‖q x‖ = 1 ∧ Quaternion.toMatrix (q x) = u x := fun x hx => by
    obtain ⟨p, hp, hpu⟩ := exists_toMatrix_eq_of_mem_specialUnitaryGroup (huG x hx)
    have : q x = p := by
      show L (u x) = p
      rw [← hpu]
      exact DFunLike.congr_fun hL p
    rw [this]
    exact ⟨hp, hpu⟩
  set F : Space 4 → Space 4 := fun x => (1 - χ x) • quaternionCoords (q x)
  have hF0 : ∀ x ∈ C, F =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    (hone x hx).mono fun y hy => by simp [F, hy]
  have hF : ContDiffOn ℝ ∞ F U := fun x hx => by
    by_cases hxC : x ∈ C
    · exact (contDiffAt_const.congr_of_eventuallyEq (hF0 x hxC)).contDiffWithinAt
    · exact (((contDiffAt_const.sub hχ.contDiffAt).smul (quaternionCoords.contDiff.contDiffAt.comp
        x (hq.contDiffAt (hW.mem_nhds ⟨hx, hxC⟩)))) : ContDiffAt ℝ ∞ F x).contDiffWithinAt
  have hnormF : ∀ x ∈ U \ C, ‖F x‖ ^ 2 = (1 - χ x) ^ 2 := fun x hx => by
    have : ‖quaternionCoords (q x)‖ = 1 := by
      rw [show ‖quaternionCoords (q x)‖ = ‖q x‖ from
        Quaternion.linearIsometryEquivTuple.norm_map _]
      exact (hval x hx).1
    simp [F, norm_smul, this]
  have hbig : ∀ x ∈ U, x ∉ tsupport χ → 1 ≤ ‖F x‖ := fun x hx hxK => by
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxK
    have hxC : x ∉ C := fun h => one_ne_zero ((hone x h).self_of_nhds.symm.trans h0)
    have h2 := hnormF x ⟨hx, hxC⟩
    rw [h0] at h2
    nlinarith [norm_nonneg (F x)]
  obtain ⟨k, hk⟩ := Degree.exists_int_setIntegral_det_fderiv_mul_comp
    (volume : Measure (Space 4)) hU hχc.isCompact hχU hF one_pos hbig
  refine ⟨k, ?_⟩
  -- the test function
  set h : Space 4 → ℝ := fun y => radialBump (‖y‖ ^ 2)
  have hh : ContDiff ℝ ∞ h := contDiff_radialBump.comp (contDiff_id.norm_sq ℝ)
  have hhs : Function.support h ⊆ closedBall 0 (3 / 4) := fun y hy => by
    by_contra hyb
    rw [mem_closedBall_zero_iff, not_le] at hyb
    exact hy (radialBump_eq_zero (by nlinarith))
  have hhs' : tsupport h ⊆ closedBall 0 (3 / 4) := closure_minimal hhs isClosed_closedBall
  have hI := hk h hh ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hhs')
    (hhs'.trans (closedBall_subset_ball (by norm_num)))
  rw [integral_radialBump] at hI
  -- the cut-off which makes the pairing a pull-back
  set N := bumpMoment 1
  set ψ : Space 4 → ℝ := fun x => 1 - N⁻¹ * bumpMoment (1 - χ x)
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub (contDiff_const.mul (contDiff_bumpMoment.comp (contDiff_const.sub hχ)))
  have hpdψ : ∀ i x, pd i ψ x =
      N⁻¹ * (radialBump ((1 - χ x) ^ 2) * (1 - χ x) ^ 3) * pd i χ x := fun i x => by
    have h1 := ((hasDerivAt_bumpMoment (1 - χ x)).comp_hasFDerivAt x
      ((hχ.differentiable (by simp) x).hasFDerivAt.const_sub 1)).const_mul N⁻¹ |>.const_sub 1
    show fderiv ℝ ψ x (basisVec i) = _
    rw [show fderiv ℝ ψ x = _ from h1.fderiv]
    simp [pd]
    ring
  have hpair : ∀ x ∈ U \ C, cubicPairing traceRe ψ u x =
      12 / N * ((fderiv ℝ F x).det * h (F x)) := fun x hx => by
    rw [det_fderiv_smul_coords hW hq (fun y hy => (hval y hy).1) (fun y hy => (hval y hy).2) hχ hx]
    simp only [h, hnormF x hx, cubicPairing, alt4, alt3, hpdψ]
    ring
  have hψint : ∫ x in U \ C, cubicPairing traceRe ψ u x = 24 * π ^ 2 * k := by
    rw [setIntegral_congr_fun hW.measurableSet hpair, integral_const_mul,
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet sdiff_subset
        fun x hx => ?_, hI]
    · have : N ≠ 0 := bumpMoment_one_pos.ne'
      field_simp
      ring
    · have hxC : x ∈ C := by_contra fun h => hx.2 ⟨hx.1, h⟩
      rw [(hF0 x hxC).fderiv_eq]
      simp [ContinuousLinearMap.det]
  -- the two cut-offs differ by a function with compact support off `C`
  have hzero : ∀ x ∉ tsupport χ, ψ x = 0 := fun x hx => by
    simp [ψ, image_eq_zero_of_notMem_tsupport hx, N, bumpMoment_one_pos.ne']
  have hψC : ∀ x ∈ C, ψ =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    (hone x hx).mono fun y hy => by simp [ψ, hy, bumpMoment]
  have hdiff : tsupport (fun x => χ x - ψ x) ⊆ tsupport χ :=
    closure_minimal (fun x hx => by_contra fun h => hx (by
      simp [image_eq_zero_of_notMem_tsupport h, hzero x h])) (isClosed_tsupport _)
  have hdiffC : tsupport (fun x => χ x - ψ x) ⊆ U \ C := fun x hx =>
    ⟨hχU (hdiff hx), fun hxC => notMem_tsupport_iff_eventuallyEq.2
      (((hone x hxC).and (hψC x hxC)).mono fun y hy => by simp [hy.1, hy.2]) hx⟩
  have hunit : ∀ x ∈ U \ C, u x ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun x hx =>
    (Matrix.mem_specialUnitaryGroup_iff.1 (huG x hx)).1
  have h0 := setIntegral_cubicPairing_eq_zero traceRe traceRe_mul_comm hW hu hunit (hχ.sub hψ)
    (hχc.isCompact.of_isClosed_subset (isClosed_tsupport _) hdiff) hdiffC
  have hint : ∀ φ : Space 4 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ tsupport χ →
      (∀ x ∈ C, φ =ᶠ[𝓝 x] fun _ => 1) →
      IntegrableOn (cubicPairing traceRe φ u) (U \ C) := by
    intro φ hφ hφs hφC
    set K := tsupport (fderiv ℝ φ)
    have hK : IsCompact K := hχc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_fderiv_subset ℝ).trans hφs)
    have hKW : K ⊆ U \ C := fun x hx => ⟨hχU (((tsupport_fderiv_subset ℝ).trans hφs) hx),
      fun hxC => notMem_tsupport_iff_eventuallyEq.2
        (((hφC x hxC).eventuallyEq_nhds).mono fun y hy => by simp [hy.fderiv_eq]) hx⟩
    refine integrableOn_of_eq_zero hW hK hKW ?_ fun x _ hx => by
      simp [cubicPairing, alt4, alt3, pd, image_eq_zero_of_notMem_tsupport hx]
    have hpc : ∀ i, Continuous fun x => pd i φ x := fun i =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hρc : ∀ i, ContinuousOn (fun x => rightDeriv u i x) (U \ C) := fun i =>
      (contDiffOn_rightDeriv hW hu i).continuousOn
    have htc : ∀ j k l, ContinuousOn
        (fun x => traceRe (rightDeriv u j x * rightDeriv u k x * rightDeriv u l x)) (U \ C) :=
      fun j k l => traceRe.continuous.comp_continuousOn (((hρc j).mul (hρc k)).mul (hρc l))
    show ContinuousOn (fun x => cubicPairing traceRe φ u x) _
    simp only [cubicPairing, alt4, alt3]
    fun_prop
  have hlin : ∀ x, cubicPairing traceRe (fun y => χ y - ψ y) u x =
      cubicPairing traceRe χ u x - cubicPairing traceRe ψ u x := fun x => by
    have hsub : ∀ i, pd i (fun y => χ y - ψ y) x = pd i χ x - pd i ψ x := fun i => by
      simp only [pd]
      rw [fderiv_fun_sub (hχ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
      rfl
    simp only [cubicPairing, alt4, alt3, hsub]
    ring
  change ∫ x in U \ C, cubicPairing traceRe (fun y => χ y - ψ y) u x = 0 at h0
  rw [show (∫ x in U \ C, cubicPairing traceRe (fun y => χ y - ψ y) u x) =
      ∫ x in U \ C, (cubicPairing traceRe χ u x - cubicPairing traceRe ψ u x) from
      setIntegral_congr_fun hW.measurableSet fun x _ => hlin x,
    integral_sub (hint χ hχ subset_rfl hone) (hint ψ hψ (closure_minimal
      (fun x hx => by_contra fun h => hx (hzero x h)) (isClosed_tsupport _)) hψC), hψint,
    sub_eq_zero] at h0
  exact h0

end Gauge.EnergyQuantization
