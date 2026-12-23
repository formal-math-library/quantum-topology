/-
The round Hermitian metric of the Riemann sphere.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The round metric of the Riemann sphere

In both coordinates `z` and `1 / z` of the sphere the metric is the flat metric times
`(1 + |z|²)⁻²`, so it is smooth, and multiplication by `i` is an isometry of it.

## Main definitions and results

* `HeegaardFloer.SphereMetric.roundMetric`: the metric.
* `HeegaardFloer.SphereMetric.roundMetric_mul_I`: multiplication by `i` is an isometry of it.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace HeegaardFloer

namespace SphereMetric

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The bilinear form `Re (conj u * v) = u.re * v.re + u.im * v.im` on the plane. -/
private def flatForm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.reCLM + Complex.imCLM.smulRight Complex.imCLM

/-- The formula of the bilinear form. -/
private theorem flatForm_apply (u v : ℂ) : flatForm u v = u.re * v.re + u.im * v.im := by
  simp [flatForm]

/-- The factor of the metric in a coordinate. -/
def factor (z : ℂ) : ℝ :=
  ((1 + Complex.normSq z) ^ 2)⁻¹

/-- The factor is positive. -/
theorem factor_pos (z : ℂ) : 0 < factor z := by
  have := Complex.normSq_nonneg z
  unfold factor
  positivity

/-- The factor is smooth. -/
theorem contDiff_factor : ContDiff ℝ ∞ factor := by
  have h : ContDiff ℝ ∞ fun z : ℂ => 1 + (z.re * z.re + z.im * z.im) :=
    contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  simp only [← Complex.normSq_apply] at h
  exact (h.pow 2).inv fun z => by
    have := Complex.normSq_nonneg z
    positivity

/-- The factor at a point, in the chart at the point. -/
def pointFactor (x : OnePoint ℂ) : ℝ :=
  factor (chartAt ℂ x x)

/-- The two coordinates of a point are inverse to each other. -/
theorem chartInfty_coe {z : ℂ} (hz : z ≠ 0) : chartInfty (z : OnePoint ℂ) = z⁻¹ := by
  rw [chartInfty_apply, sphereInv_coe_of_ne hz, chartZero_coe]

/-- In the chart at a point `x` the metric is the flat one times the factor. -/
theorem pointFactor_mul_flatForm {x y : OnePoint ℂ} (hy : y ∈ (chartAt ℂ x).source) (u v : ℂ) :
    pointFactor y * flatForm
        ((tangentBundleCore 𝓘(ℝ, ℂ) (OnePoint ℂ)).coordChange (achart ℂ x) (achart ℂ y) y u)
        ((tangentBundleCore 𝓘(ℝ, ℂ) (OnePoint ℂ)).coordChange (achart ℂ x) (achart ℂ y) y v) =
      factor (chartAt ℂ x y) * flatForm u v := by
  have hself : chartAt ℂ y = chartAt ℂ x →
      pointFactor y * flatForm
          ((tangentBundleCore 𝓘(ℝ, ℂ) (OnePoint ℂ)).coordChange (achart ℂ x) (achart ℂ y) y u)
          ((tangentBundleCore 𝓘(ℝ, ℂ) (OnePoint ℂ)).coordChange (achart ℂ x) (achart ℂ y) y v) =
        factor (chartAt ℂ x y) * flatForm u v := fun h => by
    have ha : achart ℂ x = achart ℂ y := Subtype.ext h.symm
    have hy' : y ∈ (tangentBundleCore 𝓘(ℝ, ℂ) (OnePoint ℂ)).baseSet (achart ℂ y) :=
      mem_chart_source ℂ y
    rw [ha, (tangentBundleCore 𝓘(ℝ, ℂ) (OnePoint ℂ)).coordChange_self _ _ hy',
      (tangentBundleCore 𝓘(ℝ, ℂ) (OnePoint ℂ)).coordChange_self _ _ hy', pointFactor, h]
  induction x using OnePoint.rec with
  | coe a =>
    refine hself ?_
    obtain ⟨z, rfl⟩ : y ∈ range ((↑) : ℂ → OnePoint ℂ) := chartZero_source ▸ hy
    rfl
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact hself rfl
    | coe z =>
      have hz : z ≠ 0 := by
        rintro rfl
        have h : ((0 : ℂ) : OnePoint ℂ) ∈ chartInfty.source := hy
        simp [chartInfty_source] at h
      have hy0 : chartInfty (z : OnePoint ℂ) = z⁻¹ := chartInfty_coe hz
      have hev : (fun w : ℂ => chartZero (chartInfty.symm w)) =ᶠ[𝓝 z⁻¹] fun w => w⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds (inv_ne_zero hz)] with w hw
        rw [chartInfty_symm_apply, sphereInv_coe_of_ne hw, chartZero_coe]
      have hd : ∀ t : ℂ, (tangentBundleCore 𝓘(ℝ, ℂ) (OnePoint ℂ)).coordChange
          (achart ℂ (OnePoint.infty : OnePoint ℂ)) (achart ℂ (z : OnePoint ℂ)) z t = -(z ^ 2) * t := fun t => by
        rw [tangentBundleCore_coordChange]
        simp only [coe_achart, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
          Set.range_id, fderivWithin_univ, modelWithCornersSelf_partialEquiv,
          PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe]
        show fderiv ℝ (fun w : ℂ => chartZero (chartInfty.symm w)) (chartInfty (z : OnePoint ℂ))
          t = _
        rw [hy0, hev.fderiv_eq, (((hasFDerivAt_inv (inv_ne_zero hz)).restrictScalars ℝ)).fderiv]
        simp
        ring
      rw [hd, hd, flatForm_apply, flatForm_apply]
      show factor (chartZero (z : OnePoint ℂ)) * _ = factor (chartInfty (z : OnePoint ℂ)) * _
      rw [chartZero_coe, hy0, factor, factor, map_inv₀]
      have hN : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
      have hN2 : ((-(z ^ 2) * u).re * (-(z ^ 2) * v).re + (-(z ^ 2) * u).im * (-(z ^ 2) * v).im) =
          Complex.normSq z ^ 2 * (u.re * v.re + u.im * v.im) := by
        simp [Complex.normSq_apply, sq]
        ring
      rw [hN2]
      field_simp
      ring

set_option synthInstance.maxHeartbeats 400000 in
/-- The flat form times the factor is smooth in a chart. -/
theorem contMDiffAt_factor_smul (x : OnePoint ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ∞
      (fun y => factor (chartAt ℂ x y) • flatForm) x := by
  exact ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ flatForm)).comp
        contDiff_factor).contMDiff.contMDiffAt.comp x
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source ℂ x))

set_option backward.isDefEq.respectTransparency false in
/-- The round metric of the Riemann sphere. -/
def roundMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : OnePoint ℂ => TangentSpace 𝓘(ℝ, ℂ) x where
  inner x := pointFactor x • flatForm
  symm x v w := by
    change pointFactor x * flatForm v w = pointFactor x * flatForm w v
    rw [flatForm_apply, flatForm_apply]
    ring
  pos x v hv := by
    change 0 < pointFactor x * flatForm v v
    refine mul_pos (factor_pos _) ?_
    rw [flatForm_apply]
    exact Complex.normSq_apply v ▸ Complex.normSq_pos.2 hv
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : ℂ | pointFactor x * flatForm v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ ℂ (√(pointFactor x)⁻¹ + 1)).subset fun v hv => ?_
    rw [Set.mem_ofPred_eq, flatForm_apply, ← Complex.normSq_apply, mul_comm] at hv
    replace hv : Complex.normSq v < (pointFactor x)⁻¹ :=
      one_div (pointFactor x) ▸ (lt_div_iff₀ (show 0 < pointFactor x from factor_pos _)).2 hv
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_def]
    have := Real.sqrt_le_sqrt hv.le
    linarith
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    refine (contMDiffAt_factor_smul x).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    ext v w
    have hy' : y ∈ (chartAt ℂ x).source ∩ (Trivial.trivialization (OnePoint ℂ) ℝ).baseSet :=
      ⟨hy, Set.mem_univ _⟩
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace,
      Trivialization.linearMapAt_apply, TangentBundle.symmL_trivializationAt_eq_core hy]
    rw [if_pos hy']
    simpa [tangentBundleCore_coordChange, TangentSpace] using pointFactor_mul_flatForm hy v w

/-- Multiplication by `i` is an isometry of the round metric. -/
theorem roundMetric_mul_I (x : OnePoint ℂ) (u v : ℂ) :
    roundMetric.inner x (Complex.I * u) (Complex.I * v) = roundMetric.inner x u v := by
  show pointFactor x * flatForm _ _ = pointFactor x * flatForm u v
  rw [flatForm_apply, flatForm_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

end SphereMetric

end HeegaardFloer
