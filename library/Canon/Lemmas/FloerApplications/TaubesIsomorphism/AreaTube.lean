/-
A one-form on the solid tube without closed Reeb orbits that has the area form of the plane, and
the cylinder over the axis there.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.SaddleCylinder

/-!
# The area tube

The form `(x dy - y dx) / 2` on the solid tube has the differential `dx ∧ dy`, whose kernel is
spanned by the axis direction, on which the form vanishes.  So it has no Reeb vector and no closed
Reeb orbit, while its differential still measures frames of the plane.  On the cylinder over the
axis the points of a circle round either puncture and their heights and angles are computed.
-/

noncomputable section

namespace FarFloer.Taubes.AreaTube

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact EmbeddedContact.StandardTube
open Canon.Models.RiemannSphereOnePoint
open SaddleCylinder (cylinder cyl map_axis mem_interior_iff deriv_apply height)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The area form upstairs. -/
def areaUpstairs (p : RadialForm.Space3) : RadialForm.Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  SaddleTube.upstairs 0 p - RadialForm.dx 2

/-- The one-form `(x dy - y dx) / 2` on the tube. -/
def areaForm : (q : SolidTube) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ :=
  fun q => show RadialForm.Space3 [⋀^Fin 1]→L[ℝ] ℝ from areaUpstairs !₂[q.1.1, q.1.2, 0]

/-- The value of the form on one vector. -/
theorem areaForm_apply (q : SolidTube) (v : Space) :
    areaForm q (fun _ => v) = -(q.1.2 / 2) * v 0 + q.1.1 / 2 * v 1 := by
  refine (congrArg₂ (· - ·) (SaddleTube.upstairs_apply 0 !₂[q.1.1, q.1.2, 0] v)
    (RadialForm.dx_apply 2 fun _ => v)).trans ?_
  simp

/-- In a chart the form is the form upstairs. -/
theorem formInChart_eq (x₀ : SolidTube) {z : RadialForm.Space3}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    Manifold.formInChartB (𝓡 3) x₀ areaForm z = areaUpstairs z := by
  have hq := (extChartAt (𝓡 3) x₀).map_target hz
  have key : ∀ q : SolidTube, q = SolidTube.proj z → q ∈ (extChartAt (𝓡 3) x₀).source →
      (areaForm q).compContinuousLinearMap (tangentCoordChange (𝓡 3) x₀ q q) = areaUpstairs z := by
    rintro q rfl h
    rw [SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
    ext v
    exact congrArg (fun η : RadialForm.Space3 [⋀^Fin 1]→L[ℝ] ℝ => η v - RadialForm.dx 2 v)
      (SaddleTube.saddleForm_proj 0 z)
  exact key _ (SolidTube.extChartAt_symm_apply x₀ z) hq

/-- The differential is the area form of the plane. -/
theorem extDeriv_areaForm (q : SolidTube) (u v : Space) :
    Manifold.extDeriv (𝓡 3) areaForm q ![u, v] = u 0 * v 1 - u 1 * v 0 := by
  set p := extChartAt (𝓡 3) q q with hp
  have read : ∀ (β : (x : SolidTube) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (g : RadialForm.Space3 → RadialForm.Space3 [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ w ∈ (extChartAt (𝓡 3) q).target, Manifold.formInChartB (𝓡 3) q β w = g w) →
        Manifold.extDeriv (𝓡 3) β q = _root_.extDeriv g p := fun β g h => by
    have hev : Manifold.formInChartB (𝓡 3) q β =ᶠ[𝓝 p] g := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) q] with w hw
      exact h w hw
    show extDerivWithin (Manifold.formInChartB (𝓡 3) q β) (range (𝓡 3)) p = _
    rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ, hev.extDeriv_eq]
  have e : _root_.extDeriv areaUpstairs p = _root_.extDeriv (SaddleTube.upstairs 0) p := by
    unfold _root_.extDeriv areaUpstairs
    rw [fderiv_sub_const]
  have h := SaddleTube.extDeriv_saddleForm 0 q u v
  rw [read _ _ fun w hw => SaddleTube.formInChart_eq 0 q hw, ← e,
    ← read _ _ fun w hw => formInChart_eq q hw] at h
  refine h.trans ?_
  ring

/-- The form has no Reeb vector. -/
theorem not_isReebVector (q : SolidTube) (v : Space) : ¬ IsReebVector areaForm q v := by
  rintro ⟨h1, h2⟩
  have ha := (extDeriv_areaForm q v (!₂[1, 0, 0] : Space)).symm.trans (h2 _)
  have hb := (extDeriv_areaForm q v (!₂[0, 1, 0] : Space)).symm.trans (h2 _)
  have h := (areaForm_apply q v).symm.trans h1
  simp at ha hb
  simp [ha, hb] at h

/-- The form has no closed Reeb orbit. -/
theorem notMem_reebOrbits (C : Set SolidTube) : C ∉ reebOrbits areaForm := by
  rintro ⟨γ, T, h, -⟩
  exact not_isReebVector _ _ (h.2.1.2 0)

/-- Over the axis the form vanishes. -/
theorem contactCovector_area (c : ℝ) (v : Space) :
    contactCovector areaForm (SaddleTube.axis c) v = 0 := by
  have e : Function.update (0 : Fin 1 → Space) 0 v = fun _ => v := by
    funext i
    fin_cases i
    simp
  refine Eq.trans (congrArg (show Space [⋀^Fin 1]→L[ℝ] ℝ from areaForm (SaddleTube.axis c)) e) ?_
  refine (areaForm_apply _ v).trans ?_
  simp [SaddleTube.axis]

/-- Over the axis the metric of the form sees the height and the plane. -/
theorem metricForm_area (c : ℝ) (e e' : ℝ × Space) :
    metricForm areaForm (SaddleStructure.structureMap 0) (SaddleTube.axis c) e e' =
      e.1 * e'.1 + (e.2 0 * e'.2 0 + e.2 1 * e'.2 1) := by
  have h : metricForm areaForm (SaddleStructure.structureMap 0) (SaddleTube.axis c) e e' = e.1 * e'.1 +
      Manifold.extDeriv (𝓡 3) areaForm (SaddleTube.axis c)
        ![e.2, SaddleStructure.structureMap 0 (SaddleTube.axis c) e'.2] := by
    simp only [metricForm, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul,
      contactCovector_area, zero_mul, zero_add]
    congr 1
    refine congrArg (fun w : Fin 2 → Space => (show Space [⋀^Fin 2]→L[ℝ] ℝ from
      Manifold.extDeriv (𝓡 3) areaForm (SaddleTube.axis c)) w) ?_
    funext i
    fin_cases i
    · exact Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
    · exact Function.update_self (1 : Fin 2) _ _
  rw [h]
  erw [extDeriv_areaForm, SaddleStructure.structureMap_apply]
  simp [SaddleTube.axis]

/-- The cylinder's tangent vectors. -/
theorem curveDeriv_coe {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    curveDeriv cylinder (w : OnePoint ℂ) h =
      (1 / (2 * Real.pi) * (h / w).re, (1 / (2 * Real.pi) * (h / w).im) • basisVec 2) :=
  Prod.ext (deriv_apply hw h).1 (deriv_apply hw h).2

/-- The plane of the tube is normal to the cylinder. -/
theorem normalPart_area {w : ℂ} (hw : w ≠ 0) (a b : ℝ) :
    normalPart areaForm (SaddleStructure.structureMap 0) cylinder (w : OnePoint ℂ) (0, (!₂[a, b, 0] : Space)) =
      (0, (!₂[a, b, 0] : Space)) := by
  obtain ⟨c, hc⟩ := map_axis (w : OnePoint ℂ)
  simp only [normalPart, sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
  rw [Finset.sum_eq_zero fun h _ => ?_, sub_zero]
  rw [hc, curveDeriv_coe hw, metricForm_area c _ (0, _)]
  simp [basisVec]

/-- The puncture at the origin. -/
abbrev origin : cylinder.Domain := ((0 : ℂ) : OnePoint ℂ)

/-- The puncture at infinity. -/
abbrev far : cylinder.Domain := (OnePoint.infty : OnePoint ℂ)

/-- The points of the plane are in the chart at the origin. -/
theorem coe_mem_origin (w : ℂ) : (w : OnePoint ℂ) ∈ (chartAt ℂ origin).source := by
  show (w : OnePoint ℂ) ∈ chartZero.source
  rw [chartZero_source]
  exact mem_range_self w

/-- The non-zero points are in the chart at infinity. -/
theorem coe_mem_far {w : ℂ} (hw : w ≠ 0) : (w : OnePoint ℂ) ∈ (chartAt ℂ far).source := by
  show (w : OnePoint ℂ) ∈ chartInfty.source
  rw [chartInfty_source, mem_preimage, sphereInv_coe_of_ne hw]
  exact mem_range_self _

/-- The coordinate at the origin of a point is the point. -/
theorem chart_sub_origin (w : ℂ) :
    chartAt ℂ origin (w : OnePoint ℂ) - chartAt ℂ origin origin = w := by
  show chartZero (w : OnePoint ℂ) - chartZero ((0 : ℂ) : OnePoint ℂ) = w
  simp

/-- The coordinate at infinity of a point is its inverse. -/
theorem chart_sub_far {w : ℂ} (hw : w ≠ 0) :
    chartAt ℂ far (w : OnePoint ℂ) - chartAt ℂ far far = w⁻¹ := by
  show chartInfty (w : OnePoint ℂ) - chartInfty OnePoint.infty = w⁻¹
  rw [chartInfty_apply, chartInfty_apply, sphereInv_coe_of_ne hw, sphereInv_infty]
  simp

/-- The differential of the coordinate at the origin is the identity. -/
theorem chart_deriv_origin (w : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ origin)
      (show cylinder.Domain from (w : OnePoint ℂ))) = ContinuousLinearMap.id ℝ ℂ := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ origin)
      (show cylinder.Domain from (w : OnePoint ℂ)) (ContinuousLinearMap.id ℝ ℂ) := by
    refine hasMFDerivAt_of_coe (g := chartZero) ?_
    refine ((hasFDerivAt_id w).hasMFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    exact chartZero_coe v
  exact h.mfderiv

/-- The differential of the coordinate at infinity is that of the inverse. -/
theorem chart_deriv_far {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ far)
      (show cylinder.Domain from (w : OnePoint ℂ))) h = -h / w ^ 2 := by
  have hd : HasFDerivAt (fun v : ℂ => v⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw).hasFDerivAt).restrictScalars ℝ
  have hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ far)
      (show cylinder.Domain from (w : OnePoint ℂ))
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) := by
    refine hasMFDerivAt_of_coe (g := chartInfty) ?_
    refine hd.hasMFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    rw [chartInfty_apply, sphereInv_coe_of_ne hv, chartZero_coe]
  rw [hm.mfderiv]
  simp [div_eq_mul_inv]

/-- The circle of radius `r` round the origin, read negatively. -/
theorem endPoint_origin (r t : ℝ) :
    cylinder.endPoint origin (-1) (r, t) = (polar r t : OnePoint ℂ) := by
  refine Eq.trans ?_ (chartZero_symm_polar r t)
  show chartZero.symm _ = _
  congr 3
  simp

/-- The circle of radius `r` round infinity, read positively. -/
theorem endPoint_far {r : ℝ} (hr : 0 < r) (t : ℝ) :
    cylinder.endPoint far 1 (r, t) = (polar r⁻¹ t : OnePoint ℂ) := by
  refine Eq.trans ?_ (chartInfty_symm_polar hr t)
  show chartInfty.symm _ = _
  congr 3
  simp

/-- The height of a point. -/
theorem height_coe (w : ℂ) :
    (cylinder.map (w : OnePoint ℂ)).1 = Real.log ‖w‖ / (2 * Real.pi) :=
  height w

/-- The angle of a point, as a fraction of a turn. -/
def angle (z : cylinder.Domain) : ℝ :=
  OnePoint.rec (0 : ℝ) (fun w => w.arg / (2 * Real.pi)) z

/-- The angle is the argument over a full turn. -/
theorem angle_coe (w : ℂ) : angle (w : OnePoint ℂ) = w.arg / (2 * Real.pi) := rfl

/-- The height and angle of a point in polar coordinates. -/
theorem height_angle_polar {S t : ℝ} (ht : |t| < 1 / 2) :
    (cylinder.map (polar (Real.exp (2 * Real.pi * S)) t : OnePoint ℂ)).1 = S ∧
      angle (polar (Real.exp (2 * Real.pi * S)) t : OnePoint ℂ) = t := by
  have hp := Real.pi_pos
  have hπ : 2 * Real.pi * t ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    constructor <;> nlinarith
  rw [height_coe, angle_coe, norm_polar (Real.exp_pos _), Real.log_exp, polar,
    Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_exp_mul_I]
  have hm : toIocMod Real.two_pi_pos (-Real.pi) (2 * Real.pi * t) = 2 * Real.pi * t :=
    (toIocMod_eq_self Real.two_pi_pos).2
      (by rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]; exact hπ)
  rw [hm]
  constructor <;> field_simp

/-- The vector `2 (a ∂/∂x + b ∂/∂y)` of the plane of `a + b i`. -/
def planeVector (z : ℂ) : Space := !₂[2 * z.re, 2 * z.im, 0]

/-- The section with the height and angle as plane coordinates, and values along the other two
directions. -/
def coordSection : SectionAlong cyl := fun _ z =>
  (7, (!₂[2 * (cylinder.map z).1, 2 * angle z, 5] : Space))

end FarFloer.Taubes.AreaTube

end
