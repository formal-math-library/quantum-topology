/-
The normal operator of the cylinder over the elliptic axis of the twist tube.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.FloerApplications.Taubes.TwistStructure
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.SaddleCylinder

/-!
# The cylinder over the axis of the twist tube

Along this cylinder the normal planes are the planes of the tube, and the normal operator takes
the plane function `f` to the form `h ↦ df h + i df (i h) - (c / 2π) conj (h / w) f`.  It is
complex linear, so all the deformed operators are equal to it.

## Main result

* `FarFloer.Taubes.TwistCylinder.normalOperator_planeSection`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact EmbeddedContact.StandardTube

noncomputable section

namespace FarFloer.Taubes.TwistCylinder

open RadialForm (Space3)
open SaddleCylinder (cylinder cyl planeSection mem_interior_iff map_axis deriv_apply planeDeriv
  remove_tangent toCovector_apply toContraction_apply turn_eq)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The twist form. -/
abbrev form (c : ℝ) := TwistTube.twistForm c

/-- Its structure. -/
abbrev str (c : ℝ) := TwistStructure.structureMap c

/-- The plane vector with the coordinate `z`. -/
def planeVector (z : ℂ) : ℝ × Space3 :=
  (0, !₂[z.re, z.im, 0])

theorem reebVector_eq (c : ℝ) (q : SolidTube) :
    reebVector (form c) q = TwistTube.reebVector c q :=
  SaddleCylinder.epsilon_isReebVector (TwistTube.isContactForm_twistForm c)
    (TwistTube.reebVector_spec c q)

theorem complexStructure_apply (c : ℝ) (q : SolidTube) (e : ℝ × Space3) :
    complexStructure (form c) (str c) q e =
      (-(TwistTube.twistForm c q fun _ => e.2),
        e.1 • TwistTube.reebVector c q + (show Space3 from str c q e.2)) := by
  simp only [complexStructure, ContinuousLinearMap.prod_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', reebVector_eq,
    contactCovector]
  erw [toCovector_apply]
  rfl

/-- Over the axis the form, the structure and the pairing in coordinates. -/
theorem pairing_axis (c a : ℝ) (u v : Space3) :
    Manifold.extDeriv (𝓡 3) (form c) (SaddleTube.axis a)
        ![u, str c (SaddleTube.axis a) v] = u 0 * v 0 + u 1 * v 1 ∧
      (str c (SaddleTube.axis a) v : Space3) = !₂[-(v 1), v 0, 0] ∧
      form c (SaddleTube.axis a) (fun _ => v) = v 2 := by
  refine ⟨?_, ?_, (TwistTube.twistForm_apply c _ v).trans (by simp [SaddleTube.axis])⟩
  · erw [TwistTube.extDeriv_twistForm, TwistStructure.structureMap_apply]
    simp [SaddleTube.axis]
  · refine (TwistStructure.structureMap_apply c _ v).trans ?_
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [SaddleTube.axis]

/-- The structure at the axis. -/
theorem complexStructure_axis (c a b : ℝ) (v : Space3) :
    complexStructure (form c) (str c) (SaddleTube.axis a) (b, v) =
      (-(v 2), (!₂[-(v 1), v 0, b] : Space3)) := by
  refine (complexStructure_apply c _ _).trans
    (Prod.ext (congrArg Neg.neg (pairing_axis c a v v).2.2) ?_)
  show b • TwistTube.reebVector c _ + _ = _
  erw [(pairing_axis c a v v).2.1]
  ext i
  fin_cases i <;> simp [SaddleTube.axis, TwistTube.reebVector]

/-- Over the axis the metric is the Euclidean one. -/
theorem metricForm_axis (c a : ℝ) (e e' : ℝ × Space3) :
    metricForm (form c) (str c) (SaddleTube.axis a) e e' =
      e.1 * e'.1 + (e.2 0 * e'.2 0 + e.2 1 * e'.2 1 + e.2 2 * e'.2 2) := by
  simp only [metricForm, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, contactCovector]
  erw [toCovector_apply, toCovector_apply, toContraction_apply, (pairing_axis c a e.2 e'.2).1,
    (pairing_axis c a e.2 e.2).2.2, (pairing_axis c a e'.2 e'.2).2.2]
  ring

/-- The length over the axis. -/
theorem metricLength_axis (c a : ℝ) (e : ℝ × Space3) :
    metricLength (form c) (str c) (SaddleTube.axis a) e =
      Real.sqrt (e.1 ^ 2 + (e.2 0 ^ 2 + e.2 1 ^ 2 + e.2 2 ^ 2)) := by
  rw [metricLength, metricForm_axis]
  congr 1
  ring

theorem curveDeriv_cylinder {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    curveDeriv cylinder (w : OnePoint ℂ) h =
      (1 / (2 * Real.pi) * (h / w).re, (1 / (2 * Real.pi) * (h / w).im) • basisVec 2) :=
  Prod.ext (deriv_apply hw h).1 (deriv_apply hw h).2

/-- The normal part keeps the plane of the tube and kills the height and the axis. -/
theorem normalPart_cylinder (c : ℝ) {w : ℂ} (hw : w ≠ 0) (a : ℝ) (v : Space3) :
    normalPart (form c) (str c) cylinder (w : OnePoint ℂ) (a, v) =
      (0, (!₂[v 0, v 1, 0] : Space3)) := by
  obtain ⟨b, hb⟩ := map_axis (w : OnePoint ℂ)
  have h1 : (1 : ℂ) ≠ Complex.I := by
    intro h; simpa using congrArg Complex.re h
  obtain ⟨r1, r2⟩ := remove_tangent hw a v
  simp only [normalPart, Finset.sum_pair h1, sub_apply, ContinuousLinearMap.id_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [hb, curveDeriv_cylinder hw, curveDeriv_cylinder hw, metricForm_axis, metricForm_axis,
    metricForm_axis, metricForm_axis]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · refine Eq.trans ?_ r1
    simp [basisVec]
  · fin_cases i
    · simp [basisVec]
    · simp [basisVec]
    · refine Eq.trans ?_ r2
      simp [basisVec]

/-- The structure upstairs in the coordinates of three-space. -/
def upStructure (c : ℝ) (y : Space3) : ℝ × Space3 →L[ℝ] ℝ × Space3 :=
  (-((-(y 1 / 2)) • (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) +
      (y 0 / 2) • (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) +
      (1 + c / 2 * (y 0 * y 0 + y 1 * y 1)) • (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight (!₂[c * y 1, -(c * y 0), 1] : Space3) +
      (TwistStructure.structureUpstairs c y).comp (ContinuousLinearMap.snd ℝ ℝ Space3))

theorem differentiable_upStructure (c : ℝ) : Differentiable ℝ (upStructure c) := by
  have hS := (TwistStructure.contDiff_structureUpstairs c).differentiable (by simp)
  have hR : Differentiable ℝ fun y : Space3 => (!₂[c * y 1, -(c * y 0), 1] : Space3) := by
    rw [differentiable_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hA : Differentiable ℝ fun y : Space3 =>
      ((-(y 1 / 2)) • (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) +
        (y 0 / 2) • (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) +
        (1 + c / 2 * (y 0 * y 0 + y 1 * y 1)) •
          (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ)) := by
    fun_prop
  exact (ContinuousLinearMap.prodₗᵢ (R := ℝ) (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp
    (((hA.clm_comp (differentiable_const _)).neg).prodMk
      ((((ContinuousLinearMap.smulRightL ℝ (ℝ × Space3) Space3)
        (ContinuousLinearMap.fst ℝ ℝ Space3)).differentiable.comp hR).add
          (hS.clm_comp (differentiable_const _))))

theorem upStructure_apply (c : ℝ) (y : Space3) (a : ℝ) (v : Space3) :
    upStructure c y (a, v) =
      (-(-(y 1 / 2) * v 0 + y 0 / 2 * v 1 + (1 + c / 2 * (y 0 * y 0 + y 1 * y 1)) * v 2),
        a • (!₂[c * y 1, -(c * y 0), 1] : Space3) +
          ((-(v 1 + c * y 0 * v 2)) • TwistStructure.fieldUpstairs c y +
            (v 0 - c * y 1 * v 2) • TwistStructure.turnedUpstairs c y)) := by
  simp [upStructure, TwistStructure.structureUpstairs]

/-- The derivatives across the axis, on the plane of the height and the axis. -/
theorem fderiv_upStructure (c : ℝ) {y₀ : Space3} (h0 : y₀ 0 = 0) (h1 : y₀ 1 = 0) (a b : ℝ) :
    fderiv ℝ (upStructure c) y₀ (basisVec 0) (a, b • basisVec 2) =
        (0, (!₂[-(c * b), -(c * a), 0] : Space3)) ∧
      fderiv ℝ (upStructure c) y₀ (basisVec 1) (a, b • basisVec 2) =
        (0, (!₂[c * a, -(c * b), 0] : Space3)) := by
  have hd := (differentiable_upStructure c y₀).hasFDerivAt
  have line : ∀ e : Space3, HasDerivAt (fun t : ℝ => upStructure c (y₀ + t • e) (a, b • basisVec 2))
      (fderiv ℝ (upStructure c) y₀ e (a, b • basisVec 2)) 0 := fun e => by
    have hl : HasDerivAt (fun t : ℝ => y₀ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y₀
    have := (hd.comp_hasDerivAt_of_eq 0 hl (by simp))
    simpa using this.clm_apply (hasDerivAt_const 0 (a, b • basisVec 2))
  have sq : HasDerivAt (fun t : ℝ => t * t) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  have cu : HasDerivAt (fun t : ℝ => t * t * t) 0 0 := by
    simpa using sq.fun_mul (hasDerivAt_id (0 : ℝ))
  constructor
  · refine (line (basisVec 0)).unique ?_
    have e : (fun t : ℝ => upStructure c (y₀ + t • basisVec 0) (a, b • basisVec 2)) = fun t =>
        ((-b, (!₂[0, 0, a] : Space3)) : ℝ × Space3) +
          (t • ((0, (!₂[-(c * b), -(c * a), 0] : Space3))) +
          (t * t) • ((-(c * b / 2), (0 : Space3)))) := by
      funext t
      rw [upStructure_apply]
      refine Prod.ext ?_ (PiLp.ext fun i => ?_)
      · simp [h0, h1, basisVec]; ring
      · fin_cases i <;>
          simp [h0, h1, basisVec, TwistStructure.fieldUpstairs, TwistStructure.turnedUpstairs] <;>
          ring
    rw [e]
    refine HasDerivAt.const_add _ ?_
    exact ((((hasDerivAt_id (0 : ℝ)).smul_const _).fun_add (sq.smul_const _))).congr_deriv
      (by simp)
  · refine (line (basisVec 1)).unique ?_
    have e : (fun t : ℝ => upStructure c (y₀ + t • basisVec 1) (a, b • basisVec 2)) = fun t =>
        ((-b, (!₂[0, 0, a] : Space3)) : ℝ × Space3) +
          (t • ((0, (!₂[c * a, -(c * b), 0] : Space3))) +
          (t * t) • ((-(c * b / 2), (0 : Space3)))) := by
      funext t
      rw [upStructure_apply]
      refine Prod.ext ?_ (PiLp.ext fun i => ?_)
      · simp [h0, h1, basisVec]; ring
      · fin_cases i <;>
          simp [h0, h1, basisVec, TwistStructure.fieldUpstairs, TwistStructure.turnedUpstairs] <;>
          ring
    rw [e]
    refine HasDerivAt.const_add _ ?_
    exact ((((hasDerivAt_id (0 : ℝ)).smul_const _).fun_add (sq.smul_const _))).congr_deriv
      (by simp)

/-- The derivatives of the structure read in a chart at the axis. -/
theorem fderiv_structureInChart_axis (c d a b : ℝ) :
    let x := SaddleTube.axis d
    fderiv ℝ (structureInChart (form c) (str c) x) (extChartAt (𝓡 3) x x) (basisVec 0)
        (a, b • basisVec 2) = (0, (!₂[-(c * b), -(c * a), 0] : Space3)) ∧
      fderiv ℝ (structureInChart (form c) (str c) x) (extChartAt (𝓡 3) x x) (basisVec 1)
        (a, b • basisVec 2) = (0, (!₂[c * a, -(c * b), 0] : Space3)) := by
  intro x
  have hG : ∀ y, complexStructure (form c) (str c) (SolidTube.proj y) = upStructure c y := fun y => by
    refine ContinuousLinearMap.ext fun e => (complexStructure_apply c _ e).trans ?_
    refine Eq.trans ?_ (upStructure_apply c y e.1 e.2).symm
    refine Prod.ext ?_ (congrArg₂ (· + ·) ?_ ?_)
    · exact congrArg Neg.neg (TwistTube.twistForm_apply c _ _)
    · simp [TwistTube.reebVector, SolidTube.proj]
    · refine (congrArg (fun L : Space3 →L[ℝ] Space3 => L e.2)
        (TwistStructure.structureUpstairs_congr c y)).trans ?_
      simp [TwistStructure.structureUpstairs]
  have key : ∀ y : Space3, ∀ q : SolidTube, q = SolidTube.proj y →
      q ∈ (extChartAt (𝓡 3) x).source →
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) q x q)).comp
        ((complexStructure (form c) (str c) q).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 3) x q q))) =
        upStructure c y := by
    rintro y q rfl h
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) h,
      SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _), hG y]
    rfl
  have hev : structureInChart (form c) (str c) x =ᶠ[𝓝 (extChartAt (𝓡 3) x x)] upStructure c := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) x] with y hy
    exact key y _ (SolidTube.extChartAt_symm_apply x y) ((extChartAt (𝓡 3) x).map_target hy)
  have hp : SolidTube.proj (extChartAt (𝓡 3) x x) = x :=
    (SolidTube.extChartAt_symm_apply x _).symm.trans
      ((extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x))
  rw [hev.fderiv_eq]
  exact fderiv_upStructure c (congrArg (fun q : SolidTube => q.1.1) hp)
    (congrArg (fun q : SolidTube => q.1.2) hp) a b

/-- Turning a section of the plane. -/
theorem rotate_planeSection (c : ℝ) (f : ℂ → ℂ) :
    rotateSection (form c) (str c) cyl (planeSection f) =
      planeSection fun w => Complex.I * f w := by
  funext k x
  obtain ⟨b, hb⟩ := map_axis x
  show complexStructure (form c) (str c) (cylinder.map x).2 _ = _
  rw [hb]
  induction x using OnePoint.rec with
  | infty => exact (map_zero (complexStructure (form c) (str c) (SaddleTube.axis b)))
  | coe w =>
    exact (complexStructure_axis c b 0 _).trans (Prod.ext (neg_zero (G := ℝ)) (turn_eq (f w)))

/-- The value of the undeformed operator on a plane function, as a plane coordinate. -/
def equationValue (c : ℝ) (f : ℂ → ℂ) (w h : ℂ) : ℂ :=
  fderiv ℝ f w h + Complex.I * fderiv ℝ f w (Complex.I * h) -
    ((c / (2 * Real.pi) : ℝ) : ℂ) * (starRingEnd ℂ) (h / w) * f w

/-- The normal equation of a plane function. -/
theorem normalEquation_planeSection (c : ℝ) {f : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hf : DifferentiableAt ℝ f w) (h : ℂ) :
    normalEquation (form c) (str c) cyl (planeSection f) () (w : OnePoint ℂ) h =
      planeVector (equationValue c f w h) := by
  have hp : (w : OnePoint ℂ) ∉ (cyl ()).punctures := mem_interior_iff.2 ⟨w, hw, rfl⟩
  have e : normalEquation (form c) (str c) cyl (planeSection f) () (w : OnePoint ℂ) =
      (normalPart (form c) (str c) cylinder (w : OnePoint ℂ)).comp
        (linearisedEquation (form c) (str c) cylinder (planeSection f ()) (w : OnePoint ℂ)) := by
    classical
    exact if_neg hp
  rw [e]
  show normalPart (form c) (str c) cylinder (w : OnePoint ℂ) _ = _
  obtain ⟨b, hb⟩ := map_axis (w : OnePoint ℂ)
  have hL : linearisedEquation (form c) (str c) cylinder (planeSection f ()) (w : OnePoint ℂ) h =
      alongDeriv cylinder (planeSection f ()) (w : OnePoint ℂ) h +
        complexStructure (form c) (str c) (cylinder.map (w : OnePoint ℂ)).2
          (alongDeriv cylinder (planeSection f ()) (w : OnePoint ℂ) (mulI h)) +
        fderiv ℝ (structureInChart (form c) (str c) (cylinder.map (w : OnePoint ℂ)).2)
          (extChartAt (𝓡 3) (cylinder.map (w : OnePoint ℂ)).2 (cylinder.map (w : OnePoint ℂ)).2)
          (planeSection f () (w : OnePoint ℂ)).2
          (curveDeriv cylinder (w : OnePoint ℂ) (mulI h)) := rfl
  erw [hL]
  have hI : mulI h = Complex.I * h := rfl
  have hd : ∀ v : ℂ, alongDeriv cylinder (planeSection f ()) (w : OnePoint ℂ) v =
      (0, (!₂[(fderiv ℝ f w v).re, (fderiv ℝ f w v).im, 0] : Space3)) := fun v =>
    Prod.ext (planeDeriv hw hf.hasFDerivAt v).1 (planeDeriv hw hf.hasFDerivAt v).2
  rw [hI, hd, hd, hb, complexStructure_axis, curveDeriv_cylinder hw]
  have hv : (planeSection f () (w : OnePoint ℂ)).2 =
      (f w).re • basisVec 0 + (f w).im • basisVec 1 := by
    show (!₂[(f w).re, (f w).im, 0] : Space3) = _
    ext i; fin_cases i <;> simp [basisVec]
  rw [hv]
  simp only [map_add, map_smul, add_apply, smul_apply]
  rw [(fderiv_structureInChart_axis c b _ _).1, (fderiv_structureInChart_axis c b _ _).2]
  simp only [← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk]
  rw [normalPart_cylinder c hw]
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  have hq : Complex.I * h / w = Complex.I * (h / w) := mul_div_assoc _ _ _
  simp only [planeVector, equationValue, hq]
  generalize h / w = z
  fin_cases i <;> simp [-Complex.ofReal_div] <;> ring

/-- The operator is complex linear, so every deformation has the same value. -/
theorem normalOperator_planeSection (c : ℝ) (b : (k : Unit) → (cyl k).Domain → ℝ) {f : ℂ → ℂ}
    {w : ℂ} (hw : w ≠ 0) (hf : DifferentiableAt ℝ f w) (h : ℂ) :
    normalOperator (form c) (str c) cyl b (planeSection f) () (w : OnePoint ℂ) h =
      planeVector (equationValue c f w h) := by
  obtain ⟨a, ha⟩ := map_axis (w : OnePoint ℂ)
  simp only [normalOperator, sub_apply, smul_apply, add_apply, rotateForm,
    ContinuousLinearMap.comp_apply, rotate_planeSection]
  rw [normalEquation_planeSection c hw hf h,
    normalEquation_planeSection c hw (hf.const_mul Complex.I) h, ha]
  have hI : equationValue c (fun z => Complex.I * f z) w h = Complex.I * equationValue c f w h := by
    simp only [equationValue, fderiv_const_mul hf, smul_apply, smul_eq_mul]
    ring
  rw [hI, planeVector, planeVector, complexStructure_axis]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · simp
  · fin_cases i <;> simp

end FarFloer.Taubes.TwistCylinder

end
