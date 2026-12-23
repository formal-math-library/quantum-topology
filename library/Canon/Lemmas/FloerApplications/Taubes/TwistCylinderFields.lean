/-
Sections and forms along the cylinder over the twist axis as functions on `ℝ × ℝ/ℤ`.
-/
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming
import Canon.Lemmas.FloerApplications.Taubes.TwistCylinder
import Canon.Lemmas.FloerApplications.Taubes.TwistCylinderPoint

/-!
# Sections of the cylinder in the coordinate of the end

With `w = exp (2π (S + i t))` the admitted normal sections along the cylinder are the plane
functions of the admitted functions of `(S, t)`, the admitted targets the forms whose value on
`∂/∂S` is an admitted function, and the normal operator is `∂ₛ + i ∂ₜ - c`.

## Main results

* `FarFloer.Taubes.TwistCylinder.normalSections_eq`, `normalTargets_eq`.
* `FarFloer.Taubes.TwistCylinder.normalOperator_ofField`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact EmbeddedContact.StandardTube

noncomputable section

namespace FarFloer.Taubes.TwistCylinder

open RadialForm (Space3)
open SaddleCylinder (cylinder cyl planeSection mem_interior_iff map_axis height contMDiffAt_plane)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The plane coordinate of a vector. -/
def planeCoord (e : ℝ × Space3) : ℂ :=
  ⟨e.2 0, e.2 1⟩

/-- The section of an admitted function. -/
def ofField (u : CylinderField) : SectionAlong cyl :=
  planeSection (toCoordinate u)

open Classical in
/-- The form whose value on `∂/∂S` is the given function. -/
def formOfField (F : CylinderField) : FormAlong cyl := fun _ x =>
  OnePoint.rec 0 (fun w : ℂ => if w = 0 then 0 else
    (Complex.reCLM.smulRight ((0 : ℝ), (basisVec 0 : Space3)) +
      Complex.imCLM.smulRight ((0 : ℝ), (basisVec 1 : Space3))).comp
    ((toCoordinate F w * ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((starRingEnd ℂ) w)⁻¹) •
      Complex.conjCLE.toContinuousLinearMap)) x

theorem planeCoord_planeVector (z : ℂ) : planeCoord (planeVector z) = z := by
  apply Complex.ext <;> simp [planeCoord, planeVector]

theorem planeVector_eq (z : ℂ) :
    planeVector z = z.re • ((0 : ℝ), (basisVec 0 : Space3)) +
      z.im • ((0 : ℝ), (basisVec 1 : Space3)) := by
  refine Prod.ext (by simp [planeVector]) (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [planeVector, basisVec]

/-- The value of the form of a function. -/
theorem formOfField_apply (F : CylinderField) {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    formOfField F () (w : OnePoint ℂ) h =
      planeVector ((starRingEnd ℂ) (h / w) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ * toCoordinate F w) := by
  show (if w = 0 then (0 : ℂ →L[ℝ] ℝ × Space3) else _) h = _
  rw [if_neg hw, planeVector_eq, map_div₀, div_eq_mul_inv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply]
  congr 3 <;> ring

/-- The height at a point of the coordinates. -/
theorem height_expPoint (S t : ℝ) : ((cyl ()).map (expPoint S t : OnePoint ℂ)).1 = S := by
  rw [height, norm_expPoint, Real.log_exp]
  field_simp

theorem metricLength_planeVector (c : ℝ) (x : cylinder.Domain) (z : ℂ) :
    metricLength (form c) (str c) (cylinder.map x).2 (planeVector z) = ‖z‖ := by
  obtain ⟨b, hb⟩ := map_axis x
  rw [hb, metricLength_axis, Complex.norm_def, Complex.normSq_apply]
  congr 1
  show (0 : ℝ) ^ 2 + ((!₂[z.re, z.im, 0] : Space3) 0 ^ 2 +
    (!₂[z.re, z.im, 0] : Space3) 1 ^ 2 + (!₂[z.re, z.im, 0] : Space3) 2 ^ 2) = _
  simp [sq]

theorem metricLength_curveDeriv (c : ℝ) {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    metricLength (form c) (str c) (cylinder.map (w : OnePoint ℂ)).2
      (curveDeriv cylinder (w : OnePoint ℂ) h) = ‖h / w‖ / (2 * Real.pi) := by
  obtain ⟨b, hb⟩ := map_axis (w : OnePoint ℂ)
  rw [hb, metricLength_axis, curveDeriv_cylinder hw]
  have hk : 0 < (1 : ℝ) / (2 * Real.pi) := by positivity
  have e : ((1 / (2 * Real.pi) * (h / w).re) ^ 2 +
      ((((1 / (2 * Real.pi) * (h / w).im) • basisVec 2 : Space3) 0) ^ 2 +
        (((1 / (2 * Real.pi) * (h / w).im) • basisVec 2 : Space3) 1) ^ 2 +
        (((1 / (2 * Real.pi) * (h / w).im) • basisVec 2 : Space3) 2) ^ 2)) =
      (1 / (2 * Real.pi)) ^ 2 * Complex.normSq (h / w) := by
    rw [Complex.normSq_apply]
    simp [basisVec]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le, ← Complex.norm_def]
  ring

/-- The first plane coordinates of a smooth field along the cylinder are smooth. -/
theorem contDiffAt_of_contMDiffAt {g : ℂ → Space3} {w : ℂ}
    (h : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun v : ℂ => (⟨(cylinder.map (v : OnePoint ℂ)).2, g v⟩ : TangentBundle (𝓡 3) SolidTube))
        w) : ContDiffAt ℝ ∞ (fun v => (⟨g v 0, g v 1⟩ : ℂ)) w := by
  rw [Bundle.contMDiffAt_totalSpace] at h
  have hc : ContinuousAt (fun v : ℂ => (cylinder.map (v : OnePoint ℂ)).2) w := h.1.continuousAt
  have h2 : ContDiffAt ℝ ∞ g w := by
    refine (h.2.congr_of_eventuallyEq ?_).contDiffAt
    filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) _)] with v hv
    show g v = tangentCoordChange (𝓡 3) _ _ _ (g v)
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) hv]
    rfl
  let P : Space3 →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight Complex.I
  have e : (fun v => (⟨g v 0, g v 1⟩ : ℂ)) = fun v => P (g v) := by
    funext v
    apply Complex.ext <;> simp [P]
  rw [e]
  exact P.contDiff.contDiffAt.comp w h2

theorem coe_mem_interior {w : ℂ} (hw : w ≠ 0) : (w : OnePoint ℂ) ∈ (cyl ()).interior :=
  mem_interior_iff.2 ⟨w, hw, rfl⟩

theorem eq_zero_of_mem_punctures {w : ℂ} (h : (w : OnePoint ℂ) ∈ (cyl ()).punctures) : w = 0 := by
  by_contra hw
  exact coe_mem_interior hw h

theorem infty_mem_punctures : (OnePoint.infty : cylinder.Domain) ∈ (cyl ()).punctures := by
  by_contra h
  obtain ⟨w, -, hw⟩ := mem_interior_iff.1 h
  exact OnePoint.coe_ne_infty w hw

theorem zero_mem_punctures : (((0 : ℂ) : OnePoint ℂ) : cylinder.Domain) ∈ (cyl ()).punctures := by
  by_contra h
  obtain ⟨w, hw0, hw⟩ := mem_interior_iff.1 h
  exact hw0 (OnePoint.coe_injective hw)

/-- The admitted normal sections are those of the admitted functions. -/
theorem normalSections_eq (c : ℝ) :
    normalSections (form c) (str c) cyl = ofField '' cylinderFields := by
  ext η
  constructor
  · intro hη
    obtain ⟨hz, hs1, hs2, hn, ⟨δ, hδ, C, hC⟩, hb⟩ := hη ()
    let f : ℂ → ℂ := fun w => planeCoord (η () (w : OnePoint ℂ))
    have hval : ∀ w : ℂ, w ≠ 0 → η () (w : OnePoint ℂ) = planeVector (f w) := fun w hw => by
      refine (hn _ (coe_mem_interior hw)).symm.trans ((normalPart_cylinder c hw _ _).trans ?_)
      rfl
    have hsm : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ f w := fun w hw => by
      refine contDiffAt_of_contMDiffAt (g := fun v => (η () (v : OnePoint ℂ)).2) ?_
      refine contMDiffAt_coe_comp (g := fun x : cylinder.Domain =>
        (⟨(cylinder.map x).2, (η () x).2⟩ : TangentBundle (𝓡 3) SolidTube)) ?_
      refine hs2.contMDiffAt (Filter.mem_of_superset
        ((OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ne (x := (0 : ℂ)))).mem_nhds
          ⟨w, hw, rfl⟩) ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact coe_mem_interior hv
    refine ⟨fun S t => f (expPoint S t), ⟨contDiff_comp_expPoint hsm, periodic_comp_expPoint f,
      ⟨δ, hδ, C, fun S hS t => ?_⟩, fun ε hε => ?_⟩, ?_⟩
    · have h := hC _ (coe_mem_interior (expPoint_ne_zero S t)) (by rwa [height_expPoint])
      rw [height_expPoint, hval _ (expPoint_ne_zero S t)] at h
      erw [metricLength_planeVector] at h
      exact h
    · obtain ⟨D, hD⟩ := hb ε hε
      refine ⟨D, fun S hS t => ?_⟩
      have h := hD _ (coe_mem_interior (expPoint_ne_zero S t)) (by rwa [height_expPoint])
      rw [height_expPoint, hval _ (expPoint_ne_zero S t)] at h
      erw [metricLength_planeVector] at h
      exact h
    · funext k x
      induction x using OnePoint.rec with
      | infty => exact (hz _ infty_mem_punctures).symm
      | coe w =>
        rcases eq_or_ne w 0 with rfl | hw
        · refine Eq.trans ?_ (hz _ zero_mem_punctures).symm
          show ((0 : ℝ), (!₂[(toCoordinate _ (0 : ℂ)).re, (toCoordinate _ (0 : ℂ)).im, 0] : Space3)) = 0
          rw [toCoordinate_zero]
          ext i
          · rfl
          · fin_cases i <;> simp
        · show planeVector (toCoordinate _ w) = _
          rw [hval w hw, toCoordinate, if_neg hw, expPoint_log hw]
  · rintro ⟨u, ⟨hu, hper, ⟨δ, hδ, C, hC⟩, hb⟩, rfl⟩ k
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      ⟨δ, hδ, C, fun x hx ha => ?_⟩, fun ε hε => ?_⟩
    · induction x using OnePoint.rec with
      | infty => rfl
      | coe w =>
        obtain rfl := eq_zero_of_mem_punctures hx
        show ((0 : ℝ), (!₂[(toCoordinate u (0 : ℂ)).re, (toCoordinate u (0 : ℂ)).im, 0] : Space3)) = 0
        rw [toCoordinate_zero]
        ext i
        · rfl
        · fin_cases i <;> simp
    · have e : (fun z' : cylinder.Domain => (ofField u () z').1) = fun _ => (0 : ℝ) := by
        funext y
        induction y using OnePoint.rec <;> rfl
      exact (e ▸ contMDiff_const).contMDiffOn x hx
    · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
      exact (contMDiffAt_of_coe (contMDiffAt_plane hw
        (contDiffAt_toCoordinate ⟨hu, hper⟩ hw))).contMDiffWithinAt
    · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
      show normalPart (form c) (str c) cylinder (w : OnePoint ℂ) (0, _) = _
      rw [normalPart_cylinder c hw]
      rfl
    · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
      erw [height] at ha ⊢
      erw [metricLength_planeVector]
      exact norm_toCoordinate_le (P := fun S => 0 ≤ S) hC hw ha
    · obtain ⟨D, hD⟩ := hb ε hε
      refine ⟨D, fun x hx ha => ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
      erw [height] at ha ⊢
      erw [metricLength_planeVector]
      exact norm_toCoordinate_le (P := fun S => S ≤ 0) hD hw ha

/-- The normal operator in the coordinates of the end. -/
theorem normalOperator_ofField (c : ℝ) (b : (k : Unit) → (cyl k).Domain → ℝ) {u : CylinderField}
    (hu : IsPeriodicField u) :
    normalOperator (form c) (str c) cyl b (ofField u) =
      formOfField (cylinderOperator (fun _ _ => ((-c : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ) u) := by
  funext k x
  classical
  cases k
  induction x using OnePoint.rec with
  | infty =>
    show _ = (0 : ℂ →L[ℝ] ℝ × Space3)
    ext1 h
    have e : ∀ η, normalEquation (form c) (str c) cyl η () OnePoint.infty = 0 := fun η =>
      if_pos infty_mem_punctures
    simp [normalOperator, rotateForm, e]
  | coe w =>
    rcases eq_or_ne w 0 with rfl | hw
    · show _ = (if (0 : ℂ) = 0 then (0 : ℂ →L[ℝ] ℝ × Space3) else _)
      rw [if_pos rfl]
      ext1 h
      have e : ∀ η, normalEquation (form c) (str c) cyl η () ((0 : ℂ) : OnePoint ℂ) = 0 := fun η =>
        if_pos zero_mem_punctures
      simp [normalOperator, rotateForm, e]
    · ext1 h
      set S := Real.log ‖w‖ / (2 * Real.pi)
      set t := w.arg / (2 * Real.pi)
      set f := toCoordinate u
      have hf : DifferentiableAt ℝ f w :=
        (contDiffAt_toCoordinate hu hw).differentiableAt (by simp)
      have hfe : f w = u S t := if_neg hw
      have hg : ∀ s r : ℝ, u s r = f (expPoint s r) := fun s r =>
        (toCoordinate_expPoint hu.periodic s r).symm
      have hwe : expPoint S t = w := expPoint_log hw
      have hd : ∀ v : ℂ, HasDerivAt (fun ρ : ℝ => f (Complex.exp ((2 * Real.pi : ℝ) *
          ((S : ℂ) + (t : ℂ) * Complex.I + (ρ : ℂ) * v))))
          (fderiv ℝ f w ((2 * Real.pi : ℝ) * v * w)) 0 := fun v => by
        have h1 : HasDerivAt (fun ρ : ℝ => Complex.exp ((2 * Real.pi : ℝ) *
            ((S : ℂ) + (t : ℂ) * Complex.I + (ρ : ℂ) * v)))
            ((2 * Real.pi : ℝ) * v * w) 0 := by
          refine ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add
            ((S : ℂ) + (t : ℂ) * Complex.I)).const_mul ((2 * Real.pi : ℝ) : ℂ)).cexp.congr_deriv ?_
          rw [show ((id (0 : ℝ) : ℝ) : ℂ) = 0 by simp, zero_mul, add_zero, ← expPoint, hwe]
          simp
          ring
        refine hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 ?_
        rw [Complex.ofReal_zero, zero_mul, add_zero, ← expPoint, hwe]
      have hS : deriv (fun s => u s t) S = fderiv ℝ f w ((2 * Real.pi : ℝ) * w) := by
        have h2 := (hd 1).scomp_of_eq S ((hasDerivAt_id S).sub_const S) (by simp)
        rw [one_smul, mul_one] at h2
        refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).deriv
        simp only [hg s t, expPoint, Function.comp, id, mul_one]
        congr 2
        push_cast
        ring
      have hT : deriv (u S) t = fderiv ℝ f w ((2 * Real.pi : ℝ) * Complex.I * w) := by
        have h2 := (hd Complex.I).scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
        rw [one_smul] at h2
        refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).deriv
        simp only [hg S r, expPoint, Function.comp, id]
        congr 2
        push_cast
        ring
      rw [show ofField u = planeSection f from rfl, normalOperator_planeSection c b hw hf,
        formOfField_apply _ hw]
      congr 1
      rw [toCoordinate, if_neg hw, cylinderOperator, hS, hT, equationValue, hfe]
      set L := fderiv ℝ f w
      have hL : ∀ z : ℂ, L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L Complex.I := fun z => by
        refine (congrArg L (show z = z.re • (1 : ℂ) + z.im • Complex.I by
          apply Complex.ext <;> simp)).trans ?_
        rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      have ha : ∀ z : ℂ, L z + Complex.I * L (Complex.I * z) =
          (starRingEnd ℂ) z * (L 1 + Complex.I * L Complex.I) := fun z => by
        rw [hL z, hL (Complex.I * z), Complex.I_mul_re, Complex.I_mul_im,
          show (starRingEnd ℂ) z = (z.re : ℂ) - (z.im : ℂ) * Complex.I by
            apply Complex.ext <;> simp]
        push_cast
        linear_combination ((z.im : ℂ) * L Complex.I) * Complex.I_mul_I
      have hF : L ((2 * Real.pi : ℝ) * w) + Complex.I * L ((2 * Real.pi : ℝ) * Complex.I * w) =
          ((2 * Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) w * (L 1 + Complex.I * L Complex.I) := by
        rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I * w =
          Complex.I * (((2 * Real.pi : ℝ) : ℂ) * w) by ring, ha, map_mul, Complex.conj_ofReal]
      rw [ha h]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hF, map_div₀]
      have hcw : (starRingEnd ℂ) w ≠ 0 := fun e => hw (star_eq_zero.1 e)
      have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      push_cast at hp ⊢
      field_simp
      ring

/-- The value of an antilinear plane form is determined by its value at one. -/
theorem formValue (c : ℝ) {φ : FormAlong cyl} {w : ℂ} (hw : w ≠ 0)
    (hn : ∀ h : ℂ, normalPart (form c) (str c) cylinder (w : OnePoint ℂ)
        (φ () (w : OnePoint ℂ) h) = φ () (w : OnePoint ℂ) h ∧
      φ () (w : OnePoint ℂ) (Complex.I * h) =
        -complexStructure (form c) (str c) (cylinder.map (w : OnePoint ℂ)).2
          (φ () (w : OnePoint ℂ) h)) (h : ℂ) :
    φ () (w : OnePoint ℂ) h =
      planeVector ((starRingEnd ℂ) h * planeCoord (φ () (w : OnePoint ℂ) 1)) := by
  obtain ⟨a, ha⟩ := map_axis (w : OnePoint ℂ)
  set z := planeCoord (φ () (w : OnePoint ℂ) 1)
  have h1 : φ () (w : OnePoint ℂ) 1 = planeVector z :=
    (hn 1).1.symm.trans ((normalPart_cylinder c hw _ _).trans rfl)
  have hI : φ () (w : OnePoint ℂ) Complex.I = planeVector (-Complex.I * z) := by
    have h2 := (hn 1).2
    rw [mul_one, h1, ha] at h2
    refine h2.trans ?_
    show -complexStructure (form c) (str c) (SaddleTube.axis a) ((0 : ℝ), _) = _
    rw [complexStructure_axis]
    refine Prod.ext (by simp [planeVector]) (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [planeVector]
  have hh : h = h.re • (1 : ℂ) + h.im • Complex.I := by apply Complex.ext <;> simp
  refine ((congrArg (φ () (w : OnePoint ℂ)) hh).trans (map_add _ _ _)).trans ?_
  rw [map_smul, map_smul, h1, hI]
  refine Prod.ext (by simp [planeVector]) (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [planeVector]

/-- The admitted targets are the forms of the admitted functions. -/
theorem normalTargets_eq (c : ℝ) :
    normalTargets (form c) (str c) cyl = formOfField '' cylinderFields := by
  ext φ
  constructor
  · intro hφ
    obtain ⟨hz, hsm, hn, ⟨δ, hδ, C, hC⟩, hb⟩ := hφ ()
    let g : ℂ → ℂ := fun w => planeCoord (φ () (w : OnePoint ℂ) 1)
    let F : ℂ → ℂ := fun w => ((2 * Real.pi : ℝ) : ℂ) * (starRingEnd ℂ) w * g w
    have hg : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ g w := fun w hw => by
      refine contDiffAt_of_contMDiffAt (g := fun v => (φ () (v : OnePoint ℂ) 1).2) ?_
      have hop : IsOpen {v : ℂ | v ≠ 0} := isOpen_ne
      have h := (hsm _ (coe_mem_interior hw)).2
      refine (h.contMDiffAt (Filter.mem_of_superset (hop.mem_nhds hw) fun v hv => ⟨?_,
        coe_mem_interior hv⟩)).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
      · show v ∈ Canon.Models.RiemannSphereOnePoint.chartZero.target
        simp [Canon.Models.RiemannSphereOnePoint.chartZero_target]
      · show (⟨_, (φ () (v : OnePoint ℂ) 1).2⟩ : TangentBundle (𝓡 3) SolidTube) =
          ⟨_, (φ () (v : OnePoint ℂ) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
            (Canon.Models.RiemannSphereOnePoint.chartZero.symm : ℂ → cylinder.Domain) v) 1)).2⟩
        rw [mfderiv_chartZero_symm]
        rfl
    have hval : ∀ S t : ℝ, φ () (expPoint S t : OnePoint ℂ) ((2 * Real.pi : ℝ) * expPoint S t) =
        planeVector (F (expPoint S t)) := fun S t => by
      rw [formValue c (expPoint_ne_zero S t) (hn _ (coe_mem_interior (expPoint_ne_zero S t))),
        map_mul, Complex.conj_ofReal]
    have hlen : ∀ S t : ℝ, metricLength (form c) (str c)
        (cylinder.map (expPoint S t : OnePoint ℂ)).2
          (curveDeriv cylinder (expPoint S t : OnePoint ℂ) ((2 * Real.pi : ℝ) * expPoint S t)) =
        1 := fun S t => by
      rw [metricLength_curveDeriv c (expPoint_ne_zero S t),
        mul_div_assoc, div_self (expPoint_ne_zero S t), mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.two_pi_pos.le, div_self Real.two_pi_pos.ne']
    refine ⟨fun S t => F (expPoint S t), ⟨contDiff_comp_expPoint fun w hw =>
        (contDiffAt_const.mul Complex.conjCLE.contDiff.contDiffAt).mul (hg w hw),
      periodic_comp_expPoint F, ⟨δ, hδ, C, fun S hS t => ?_⟩, fun ε hε => ?_⟩, ?_⟩
    · have h := hC _ (coe_mem_interior (expPoint_ne_zero S t))
        ((2 * Real.pi : ℝ) * expPoint S t) (by rwa [height_expPoint])
      rw [height_expPoint, hval] at h
      erw [metricLength_planeVector, hlen] at h
      simpa using h
    · obtain ⟨D, hD⟩ := hb ε hε
      refine ⟨D, fun S hS t => ?_⟩
      have h := hD _ (coe_mem_interior (expPoint_ne_zero S t))
        ((2 * Real.pi : ℝ) * expPoint S t) (by rwa [height_expPoint])
      rw [height_expPoint, hval] at h
      erw [metricLength_planeVector, hlen] at h
      simpa using h
    · funext k x
      cases k
      induction x using OnePoint.rec with
      | infty => exact (hz _ infty_mem_punctures).symm
      | coe w =>
        rcases eq_or_ne w 0 with rfl | hw
        · exact (if_pos rfl).trans (hz _ zero_mem_punctures).symm
        · ext1 h
          rw [formOfField_apply _ hw, formValue c hw (hn _ (coe_mem_interior hw)) h,
            toCoordinate, if_neg hw, expPoint_log hw]
          congr 1
          simp only [F, g, map_div₀]
          have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
          have hcw : (starRingEnd ℂ) w ≠ 0 := fun e => hw (star_eq_zero.1 e)
          field_simp
  · rintro ⟨F, ⟨hF, hper, ⟨δ, hδ, C, hC⟩, hb⟩, rfl⟩ k
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h => ?_, ⟨δ, hδ, C, fun x hx h ha => ?_⟩,
      fun ε hε => ?_⟩
    · induction x using OnePoint.rec with
      | infty => rfl
      | coe w =>
        obtain rfl := eq_zero_of_mem_punctures hx
        exact if_pos rfl
    · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
      have hS : ∀ v : ℂ, (Canon.Models.RiemannSphereOnePoint.chartZero.symm v : OnePoint ℂ) ∈
          (cyl ()).interior → v ≠ 0 := fun v hv h0 => by
        subst h0
        exact hv zero_mem_punctures
      have hval : ∀ v : ℂ, v ≠ 0 → chartValue cyl (formOfField F k) (w : OnePoint ℂ) v =
          planeVector ((starRingEnd ℂ) (1 / v) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ * toCoordinate F v) :=
        fun v hv => by
          show formOfField F () (v : OnePoint ℂ) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
            (Canon.Models.RiemannSphereOnePoint.chartZero.symm : ℂ → cylinder.Domain) v) 1) = _
          rw [mfderiv_chartZero_symm]
          exact formOfField_apply F hv 1
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · refine (contMDiffWithinAt_const (c := (0 : ℝ))).congr (fun v' hv' => ?_) ?_
        · rw [hval v' (hS v' hv'.2)]; rfl
        · rw [hval v (hS v hv.2)]; rfl
      · have hv0 := hS v hv.2
        have hf : ContDiffAt ℝ ∞ (fun v => (starRingEnd ℂ) (1 / v) *
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ * toCoordinate F v) v :=
          ((Complex.conjCLE.contDiff.contDiffAt.comp v
            ((contDiffAt_const.div contDiffAt_id hv0).restrict_scalars ℝ)).mul contDiffAt_const).mul
              (contDiffAt_toCoordinate ⟨hF, hper⟩ hv0)
        refine (contMDiffAt_plane hv0 hf).contMDiffWithinAt.congr (fun v' hv' => ?_) ?_
        · rw [hval v' (hS v' hv'.2)]; rfl
        · rw [hval v hv0]; rfl
    · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
      cases k
      obtain ⟨a, ha⟩ := map_axis (w : OnePoint ℂ)
      rw [formOfField_apply F hw, formOfField_apply F hw]
      refine ⟨?_, ?_⟩
      · show normalPart (form c) (str c) cylinder (w : OnePoint ℂ) ((0 : ℝ), _) = _
        rw [normalPart_cylinder c hw]
        refine Prod.ext rfl (PiLp.ext fun i => ?_)
        fin_cases i <;> simp [planeVector]
      · show _ = -complexStructure (form c) (str c) (cylinder.map (w : OnePoint ℂ)).2
          ((0 : ℝ), _)
        rw [ha, complexStructure_axis]
        refine Prod.ext (by simp [planeVector]) (PiLp.ext fun i => ?_)
        fin_cases i <;>
          simp [planeVector, mul_div_assoc, -map_div₀, -Complex.ofReal_mul, mul_assoc]
    · obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
      cases k
      erw [height] at ha ⊢
      rw [formOfField_apply F hw]
      erw [metricLength_planeVector, metricLength_curveDeriv c hw]
      have hle := norm_toCoordinate_le (P := fun S => 0 ≤ S) hC hw ha
      calc ‖(starRingEnd ℂ) (h / w) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ * toCoordinate F w‖
          = ‖h / w‖ / (2 * Real.pi) * ‖toCoordinate F w‖ := by
            rw [norm_mul, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg Real.two_pi_pos.le]
            ring
        _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hle (by positivity)
    · obtain ⟨D, hD⟩ := hb ε hε
      refine ⟨D, fun x hx h ha => ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hx
      cases k
      erw [height] at ha ⊢
      rw [formOfField_apply F hw]
      erw [metricLength_planeVector, metricLength_curveDeriv c hw]
      have hle := norm_toCoordinate_le (P := fun S => S ≤ 0) hD hw ha
      calc ‖(starRingEnd ℂ) (h / w) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ * toCoordinate F w‖
          = ‖h / w‖ / (2 * Real.pi) * ‖toCoordinate F w‖ := by
            rw [norm_mul, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg Real.two_pi_pos.le]
            ring
        _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hle (by positivity)

end FarFloer.Taubes.TwistCylinder

end
