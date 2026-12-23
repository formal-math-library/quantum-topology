/-
The standard structure carried by the Reeb flow from the planes through the origin.
-/
import Canon.KnotContact.CauchyRiemann
import Canon.Lemmas.KnotContact.LinearisedStrip
import Canon.Lemmas.KnotContact.StandardCylindrical
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The standard structure carried by the Reeb flow

On the contact planes the differential of the Reeb flow for the time `τ` is `(a, b) ↦ (a + τ b, b)`
in horizontal and normalised vertical components.  `flowStructure` conjugates the standard
structure by it with `τ` the height `⟪q, p⟫ / ‖p‖` of the point over the plane through the origin
orthogonal to the covector.  It is cylindrical and invariant under the Reeb flow on the contact
planes, so its linearisation along the cylinder over a chord has no term of order zero, also in the
coordinate of the half plane.

## Main statements

* `KnotContact.isCylindrical_flowStructure`.
* `KnotContact.linearPotential_flowStructure`: the term of order zero vanishes along cylinders.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open StructureModels (standard standard_apply contDiffAt_standard)

/-- The height over the plane through the origin, divided by the length of the covector, times the
projection across the covector. -/
def flowShear (x : Phase) : Space →L[ℝ] Space :=
  (⟪x.2, x.1⟫ / ‖x.2‖ ^ 2) •
    (ContinuousLinearMap.id ℝ Space - (‖x.2‖ ^ 2)⁻¹ • (innerSL ℝ x.2).smulRight x.2)

/-- The differential of the flow for `s` times the height, on the contact planes. -/
def flowMap (s : ℝ) (x : Phase) : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.id ℝ Phase +
    s • (ContinuousLinearMap.inl ℝ Space Space).comp
      ((flowShear x).comp (ContinuousLinearMap.snd ℝ Space Space))

/-- The standard structure carried by the flow. -/
def flowStructure (x : Phase) : Phase →L[ℝ] Phase :=
  (flowMap 1 x).comp ((standard x).comp (flowMap (-1) x))

theorem flowShear_apply (x : Phase) (w : Space) : flowShear x w =
    (⟪x.2, x.1⟫ / ‖x.2‖ ^ 2) • (w - ((‖x.2‖ ^ 2)⁻¹ * ⟪x.2, w⟫) • x.2) := by
  simp [flowShear, smul_smul]

theorem flowMap_apply (s : ℝ) (x v : Phase) :
    flowMap s x v = (v.1 + s • flowShear x v.2, v.2) := by
  simp [flowMap, Prod.ext_iff]

theorem inner_flowShear {x : Phase} (hx : x.2 ≠ 0) (w : Space) : ⟪x.2, flowShear x w⟫ = 0 := by
  have := norm_ne_zero_iff.2 hx
  rw [flowShear_apply, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem flowShear_symm (x : Phase) (v w : Space) : ⟪flowShear x v, w⟫ = ⟪v, flowShear x w⟫ := by
  simp only [flowShear_apply, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, real_inner_comm v x.2]
  ring

theorem flowShear_self {x : Phase} (hx : x.2 ≠ 0) : flowShear x x.2 = 0 := by
  rw [flowShear_apply, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), one_smul, sub_self, smul_zero]

theorem flowMap_flowMap (s : ℝ) (x v : Phase) : flowMap s x (flowMap (-s) x v) = v := by
  simp [flowMap_apply]

theorem liouvillePairing_flowMap (s : ℝ) (x v w : Phase) :
    liouvillePairing (flowMap s x v) (flowMap s x w) = liouvillePairing v w := by
  simp only [liouvillePairing, flowMap_apply, inner_add_right, real_inner_smul_right,
    ← flowShear_symm, real_inner_comm w.2 (flowShear x v.2)]
  ring

theorem flowMap_mem_contact {s : ℝ} {x : Phase} (hx : x.2 ≠ 0) {v : Phase}
    (hv : v ∈ contactSpace x) : flowMap s x v ∈ contactSpace x := by
  obtain ⟨h1, h2⟩ := hv
  exact ⟨by simp [flowMap_apply, inner_add_right, real_inner_smul_right, inner_flowShear hx, h1],
    by simpa [flowMap_apply] using h2⟩

theorem contDiffAt_flowMap (s : ℝ) {x : Phase} (hx : x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (flowMap s) x := by
  have h2 : ContDiffAt ℝ ∞ (fun y : Phase => y.2) x := contDiffAt_snd
  have hn : ContDiffAt ℝ ∞ (fun y : Phase => ‖y.2‖ ^ 2) x := h2.norm_sq ℝ
  have hne := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hS : ContDiffAt ℝ ∞ flowShear x :=
    ((h2.inner ℝ contDiffAt_fst).div hn hne).smul (contDiffAt_const.sub ((hn.inv hne).smul
      ((((innerSL ℝ (E := Space)).contDiff.contDiffAt.comp x h2).smulRight h2))))
  exact contDiffAt_const.add
    ((contDiffAt_const.clm_comp (hS.clm_comp contDiffAt_const)).const_smul s)

theorem contDiffAt_flowStructure {x : Phase} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ flowStructure x :=
  (contDiffAt_flowMap 1 hx).clm_comp
    ((contDiffAt_standard hx).clm_comp (contDiffAt_flowMap (-1) hx))

/-- It is a cylindrical structure. -/
theorem isCylindrical_flowStructure : IsCylindrical flowStructure where
  contDiffOn _ hx := (contDiffAt_flowStructure hx).contDiffWithinAt
  apply_apply x hx v := by
    have e : flowMap (-1) x (flowMap 1 x (standard x (flowMap (-1) x v))) =
        standard x (flowMap (-1) x v) := by simp [flowMap_apply]
    simp only [flowStructure, ContinuousLinearMap.comp_apply, e,
      isCylindrical_standardModel.apply_apply x hx, map_neg, flowMap_flowMap]
  apply_radial x hx := by
    have e : flowMap (-1) x ((0 : Space), x.2) = (0, x.2) := by
      simp [flowMap_apply, flowShear_self hx]
    simp [flowStructure, e, isCylindrical_standardModel.apply_radial x hx, flowMap_apply]
  mapsTo_contact x hx v hv :=
    flowMap_mem_contact hx
      (isCylindrical_standardModel.mapsTo_contact x hx _ (flowMap_mem_contact hx hv))
  pairing_pos x hx v hv hne := by
    set u := flowMap (-1) x v
    have hu : u ≠ 0 := fun e => hne (by
      rw [← flowMap_flowMap 1 x v, show flowMap (-1) x v = 0 from e, map_zero])
    have := isCylindrical_standardModel.pairing_pos x hx u (flowMap_mem_contact hx hv) hu
    rw [← liouvillePairing_flowMap 1 x] at this
    rwa [flowMap_flowMap] at this
  pairing_map x hx v hv w hw := by
    simp only [flowStructure, ContinuousLinearMap.comp_apply, liouvillePairing_flowMap]
    rw [isCylindrical_standardModel.pairing_map x hx _ (flowMap_mem_contact hx hv) _
      (flowMap_mem_contact hx hw), liouvillePairing_flowMap]
  apply_scale x c hx hc v := by
    have hS : ∀ w, flowShear (x.1, c • x.2) (c • w) = flowShear x w := fun w => by
      have := norm_ne_zero_iff.2 hx
      simp only [flowShear_apply, norm_smul, Real.norm_of_nonneg hc.le, real_inner_smul_left,
        real_inner_smul_right, smul_sub, smul_smul]
      congr 1 <;> congr 1 <;> field_simp
    have hF : ∀ (s : ℝ) (u : Phase), flowMap s (x.1, c • x.2) (u.1, c • u.2) =
        ((flowMap s x u).1, c • (flowMap s x u).2) := fun s u => by
      simp [flowMap_apply, hS]
    simp only [flowStructure, ContinuousLinearMap.comp_apply, hF,
      isCylindrical_standardModel.apply_scale x c hx hc]

theorem flowStructure_horizontal (x : Phase) (a : Space) : flowStructure x (a, 0) =
    (-(⟪x.2, x.1⟫ / ‖x.2‖) • a +
      (⟪x.2, x.1⟫ * ⟪x.2, a⟫ / ‖x.2‖ ^ 3) • x.2, -(‖x.2‖ • a)) := by
  rcases eq_or_ne x.2 0 with hx | hx
  · simp [flowStructure, flowMap_apply, standard_apply, flowShear_apply, hx]
  have := norm_ne_zero_iff.2 hx
  simp only [flowStructure, ContinuousLinearMap.comp_apply, flowMap_apply, standard_apply,
    map_zero, smul_zero, add_zero, one_smul, zero_add, map_neg, map_smul, flowShear_apply,
    Prod.mk.injEq, and_true]
  match_scalars <;> field_simp

theorem complexFrame_flowStructure (x : Phase) (ζ : Vec) : complexFrame flowStructure x ζ =
    ((horizontalRe ζ).1 + (flowStructure x ((horizontalIm ζ).1, 0)).1,
      (flowStructure x ((horizontalIm ζ).1, 0)).2) := by
  refine Prod.ext ?_ ?_ <;> simp [complexFrame, horizontalRe, horizontalIm]

theorem bijective_complexFrame_flowStructure {x : Phase} (hx : x.2 ≠ 0) :
    Function.Bijective (complexFrame flowStructure x) := by
  have hr := norm_ne_zero_iff.2 hx
  have hinj : Function.Injective (complexFrame flowStructure x) := by
    refine (injective_iff_map_eq_zero _).2 fun ζ h => ?_
    rw [complexFrame_flowStructure, flowStructure_horizontal, Prod.mk_eq_zero, neg_eq_zero,
      smul_eq_zero] at h
    have hy : (horizontalIm ζ).1 = 0 := h.2.resolve_left hr
    have h1 := h.1
    rw [hy, inner_zero_right, mul_zero, zero_div, smul_zero, zero_smul, add_zero, add_zero] at h1
    funext i
    apply Complex.ext
    · simpa [horizontalRe] using congrArg (fun v : Space => v i) h1
    · simpa [horizontalIm] using congrArg (fun v : Space => v i) hy
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])).1 hinj⟩

theorem inverse_complexFrame_flowStructure {x : Phase} (hx : x.2 ≠ 0) {ζ : Vec} {y : Phase}
    (h : complexFrame flowStructure x ζ = y) : (complexFrame flowStructure x).inverse y = ζ :=
  inverse_eq_of_bijective (bijective_complexFrame_flowStructure hx) h

/-- The derivative of the structure on a horizontal vector along the covector. -/
theorem fderiv_flowStructure_horizontal {q u : Space} {ρ : ℝ} (hu : ‖u‖ = 1) (hρ : 0 < ρ)
    (k : ℝ) (v : Phase) :
    fderiv ℝ flowStructure (q, ρ • u) v (k • u, 0) =
      ((k * ⟪u, q⟫ / ρ) • (v.2 - ⟪u, v.2⟫ • u), -((k * ⟪u, v.2⟫) • u)) := by
  have hu1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  set x : Phase := (q, ρ • u) with hxdef
  have hx : x.2 ≠ 0 := smul_ne_zero hρ.ne' (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero))
  have hx2 : ‖x.2‖ = ρ := by simp [hxdef, norm_smul, hu, abs_of_pos hρ]
  have hd : HasFDerivAt flowStructure (fderiv ℝ flowStructure x) x :=
    ((contDiffAt_flowStructure hx).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun τ : ℝ => flowStructure (x + τ • v) (k • u, 0))
      (fderiv ℝ flowStructure x v (k • u, 0)) 0 :=
    (ContinuousLinearMap.apply ℝ Phase ((k • u, 0) : Phase)).hasFDerivAt.comp_hasDerivAt _
      (hd.comp_hasDerivAt_of_eq _ hline (by simp))
  refine h1.unique ?_
  simp only [flowStructure_horizontal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  have hp : HasDerivAt (fun τ : ℝ => x.2 + τ • v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add x.2
  have hq : HasDerivAt (fun τ : ℝ => x.1 + τ • v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add x.1
  have hN := hp.inner ℝ hq
  have hM := hp.inner ℝ (hasDerivAt_const (0 : ℝ) (k • u))
  have hr : HasDerivAt (fun τ : ℝ => ‖x.2 + τ • v.2‖) ⟪u, v.2⟫ 0 := by
    have := (hp.norm_sq).sqrt (by simpa using hx)
    rw [show (fun τ : ℝ => √(‖x.2 + τ • v.2‖ ^ 2)) = fun τ => ‖x.2 + τ • v.2‖ from
      funext fun τ => Real.sqrt_sq (norm_nonneg _)] at this
    refine this.congr_deriv ?_
    simp only [zero_smul, add_zero, hx2, Real.sqrt_sq hρ.le]
    simp only [hxdef, real_inner_smul_left]
    field_simp
  have hr0 : ‖x.2 + (0 : ℝ) • v.2‖ ≠ 0 := by simpa using norm_ne_zero_iff.2 hx
  refine (HasDerivAt.prodMk
    ((((hN.div hr hr0).neg).smul_const (k • u)).add
      (((hN.mul hM).div (hr.pow 3) (pow_ne_zero 3 hr0)).smul hp))
    ((hr.smul_const (k • u)).neg)).congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, zero_smul, add_zero, hx2, inner_zero_right,
    zero_add, Prod.mk.injEq]
  simp only [hxdef, real_inner_smul_left, real_inner_smul_right, hu1, real_inner_comm u v.2,
    smul_smul]
  constructor
  · match_scalars <;> field_simp <;> ring
  · match_scalars; ring

variable {K : SpaceKnot}

/-- The unit covector of a chord. -/
theorem norm_chord_covector (c : ReebChord K) : ‖c.start.2‖ = 1 := by
  obtain ⟨_, -, hn, -⟩ := c.start_mem
  exact hn

/-- The horizontal part of the frame along a cylinder that changes with the height. -/
def heightPart (u : Space) : Vec →L[ℝ] Phase :=
  (ContinuousLinearMap.inl ℝ Space Space).comp
    ((ContinuousLinearMap.id ℝ Space - (innerSL ℝ u).smulRight u).comp
      ((ContinuousLinearMap.fst ℝ Space Space).comp horizontalIm))

/-- The vertical part of the frame along a cylinder, at the covector of length one. -/
def lengthPart : Vec →L[ℝ] Phase :=
  (ContinuousLinearMap.inr ℝ Space Space).comp
    ((ContinuousLinearMap.fst ℝ Space Space).comp horizontalIm)

theorem heightPart_apply (u : Space) (ζ : Vec) : heightPart u ζ =
    ((horizontalIm ζ).1 - ⟪u, (horizontalIm ζ).1⟫ • u, 0) := by
  simp [heightPart]

theorem lengthPart_apply (ζ : Vec) : lengthPart ζ = (0, (horizontalIm ζ).1) := by
  simp [lengthPart]

theorem hasFDerivAt_chordCylinder (c : ReebChord K) (w : ℂ) :
    HasFDerivAt (chordCylinder c)
      ((((c.length / Real.pi) • Complex.imCLM).smulRight c.start.2).prod
        ((Real.exp (c.length / Real.pi * w.re) • (c.length / Real.pi) •
          Complex.reCLM).smulRight c.start.2)) w := by
  have him : HasFDerivAt (fun v : ℂ => v.im / Real.pi * c.length)
      ((c.length / Real.pi) • Complex.imCLM) w := by
    refine (((Complex.imCLM.hasFDerivAt (x := w)).const_mul
      (c.length / Real.pi)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_))
    simp
    ring
  exact ((him.smul_const c.start.2).const_add _).prodMk
    ((((Complex.reCLM.hasFDerivAt (x := w)).const_mul (c.length / Real.pi)).exp).smul_const _)

/-- The derivative of the frame along the cylinder over a chord. -/
theorem hasFDerivAt_frame_chordCylinder (c : ReebChord K) (w : ℂ) :
    HasFDerivAt (fun v => complexFrame flowStructure (chordCylinder c v))
      (-(((c.length / Real.pi) • Complex.imCLM).smulRight (heightPart c.start.2)) -
        (Real.exp (c.length / Real.pi * w.re) • (c.length / Real.pi) •
          Complex.reCLM).smulRight lengthPart) w := by
  set u := c.start.2
  set k := c.length / Real.pi with hk
  have hu : ‖u‖ = 1 := norm_chord_covector c
  have him : HasFDerivAt (fun v : ℂ => v.im / Real.pi * c.length) (k • Complex.imCLM) w := by
    refine (((Complex.imCLM.hasFDerivAt (x := w)).const_mul k).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => ?_))
    simp [hk]
    ring
  refine ((((him.const_add ⟪u, c.start.1⟫).smul_const (heightPart u)).const_sub horizontalRe).sub
    ((((Complex.reCLM.hasFDerivAt (x := w)).const_mul k).exp).smul_const lengthPart)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hn : ‖(chordCylinder c v).2‖ = Real.exp (k * v.re) := by
    simp [chordCylinder, norm_smul, hu, u, hk]
  have he := (Real.exp_pos (k * v.re)).ne'
  rw [complexFrame_flowStructure, flowStructure_horizontal, hn]
  refine Prod.ext ?_ ?_
  · simp only [chordCylinder, real_inner_smul_left, inner_add_right, real_inner_smul_right]
    simp [hk, u, norm_chord_covector, heightPart_apply, lengthPart_apply, smul_sub, smul_smul]
    match_scalars <;> field_simp
  · simp [horizontalRe, heightPart_apply, lengthPart_apply]

/-- The derivative of the structure on the vertical vector along the covector. -/
theorem fderiv_flowStructure_vertical {q u : Space} {ρ : ℝ} (hu : ‖u‖ = 1) (hρ : 0 < ρ)
    (v : Phase) :
    fderiv ℝ flowStructure (q, ρ • u) v (0, ρ • u) =
      (ρ⁻¹ • (v.2 - ⟪u, v.2⟫ • u), 0) - flowStructure (q, ρ • u) (0, v.2) := by
  set x : Phase := (q, ρ • u) with hxdef
  have hx : x.2 ≠ 0 := smul_ne_zero hρ.ne' (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero))
  have hx2 : ‖x.2‖ = ρ := by simp [hxdef, norm_smul, hu, abs_of_pos hρ]
  have hline : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : HasDerivAt (fun τ : ℝ => x.2 + τ • v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add x.2
  have hd := ((contDiffAt_flowStructure hx).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun τ : ℝ => flowStructure (x + τ • v) (0, x.2 + τ • v.2))
      (fderiv ℝ flowStructure x v (0, x.2) + flowStructure x (0, v.2)) 0 := by
    have h := (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).clm_apply
      ((hasDerivAt_const (0 : ℝ) (0 : Space)).prodMk hp)
    simpa [Function.comp_def] using h
  have hr : HasDerivAt (fun τ : ℝ => ‖x.2 + τ • v.2‖) ⟪u, v.2⟫ 0 := by
    have := (hp.norm_sq).sqrt (by simpa using hx)
    rw [show (fun τ : ℝ => √(‖x.2 + τ • v.2‖ ^ 2)) = fun τ => ‖x.2 + τ • v.2‖ from
      funext fun τ => Real.sqrt_sq (norm_nonneg _)] at this
    refine this.congr_deriv ?_
    simp only [zero_smul, add_zero, hx2, Real.sqrt_sq hρ.le]
    simp only [hxdef, real_inner_smul_left]
    field_simp
  have h2 : HasDerivAt (fun τ : ℝ => flowStructure (x + τ • v) (0, x.2 + τ • v.2))
      (ρ⁻¹ • (v.2 - ⟪u, v.2⟫ • u), 0) 0 := by
    have he : (fun τ : ℝ => flowStructure (x + τ • v) (0, x.2 + τ • v.2)) =ᶠ[𝓝 0]
        fun τ => (‖x.2 + τ • v.2‖⁻¹ • (x.2 + τ • v.2), 0) := by
      have : ∀ᶠ τ in 𝓝 (0 : ℝ), x.2 + τ • v.2 ≠ 0 :=
        hp.continuousAt.eventually_ne (by simpa using hx)
      filter_upwards [this] with τ hτ
      simpa using isCylindrical_flowStructure.apply_radial (x + τ • v) (by simpa using hτ)
    refine (((hr.inv (by simpa using hx)).smul hp).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : Space))).congr_deriv ?_ |>.congr_of_eventuallyEq he
    simp only [Pi.inv_apply, zero_smul, add_zero, hx2, Prod.mk.injEq, and_true]
    simp only [hxdef, smul_sub, smul_smul]
    match_scalars <;> field_simp
  have e := h1.unique h2
  rw [← e, add_sub_cancel_right]

/-- The two equations of the cylinder on the variation `ζ`. -/
theorem frame_equations (c : ReebChord K) (w : ℂ) (ζ : Vec) :
    let k := c.length / Real.pi
    let X := complexFrame flowStructure (chordCylinder c w) ζ
    let A := -(k • heightPart c.start.2 ζ)
    let B := -((Real.exp (k * w.re) * k) • lengthPart ζ)
    B + flowStructure (chordCylinder c w) A +
        fderiv ℝ flowStructure (chordCylinder c w) X (k • c.start.2, 0) = 0 ∧
      A - flowStructure (chordCylinder c w) B -
        fderiv ℝ flowStructure (chordCylinder c w) X
          (0, (Real.exp (k * w.re) * k) • c.start.2) = 0 := by
  intro k X A B
  set u := c.start.2
  have hu : ‖u‖ = 1 := norm_chord_covector c
  set q := c.start.1 + (w.im / Real.pi * c.length) • u
  set ρ := Real.exp (k * w.re)
  have hρ : 0 < ρ := Real.exp_pos _
  have hx : chordCylinder c w = (q, ρ • u) := rfl
  have hX : X = complexFrame flowStructure (q, ρ • u) ζ := rfl
  have hsplit : ((0 : Space), (ρ * k) • u) = k • ((0, ρ • u) : Phase) := by
    simp [smul_smul, mul_comm]
  have hcu : c.start.2 = u := rfl
  rw [hx]
  refine ⟨?_, ?_⟩
  · rw [fderiv_flowStructure_horizontal hu hρ k, hX]
    simp only [A, B, hcu, heightPart_apply, lengthPart_apply, complexFrame_flowStructure,
      flowStructure_horizontal, Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero, norm_smul, hu,
      Real.norm_of_nonneg hρ.le, mul_one]
    refine Prod.ext ?_ ?_
    · simp [inner_neg_right, real_inner_smul_left, real_inner_smul_right, hu,
        inner_sub_right, smul_sub, smul_smul]
      match_scalars <;> field_simp <;> ring
    · simp [inner_neg_right, real_inner_smul_left, real_inner_smul_right, hu,
        inner_sub_right, smul_sub, smul_smul]
      match_scalars <;> field_simp <;> ring
  · rw [hsplit, map_smul, fderiv_flowStructure_vertical hu hρ, hX]
    have hB : B = k • ((0 : Space), -(ρ • (horizontalIm ζ).1)) := by
      simp only [B, lengthPart_apply, Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero, smul_neg,
        smul_smul, mul_comm k ρ]
      rfl
    rw [hB, map_smul]
    simp only [A, hcu, heightPart_apply, complexFrame_flowStructure, flowStructure_horizontal,
      Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero, norm_smul, hu, Real.norm_of_nonneg hρ.le,
      mul_one]
    rw [smul_sub k _ (flowStructure _ _), show ∀ a b d : Phase, a - b - (d - b) = a - d from
      fun a b d => by abel]
    refine Prod.ext ?_ ?_
    · simp [inner_neg_right, real_inner_smul_right, smul_sub, smul_smul, hρ.ne']
      match_scalars <;> field_simp <;> ring
    · simp

/-- Along the cylinder over a chord the term of order zero vanishes. -/
theorem linearPotential_flowStructure (c : ReebChord K) {w : ℂ} (hw : w ∈ endStrip) :
    linearPotential flowStructure (chordCylinder c) endStrip w = 0 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  have hud := uniqueDiffOn_endStrip w hw
  rw [linearPotential, (hasFDerivAt_frame_chordCylinder c w).hasFDerivWithinAt.fderivWithin hud,
    (hasFDerivAt_chordCylinder c w).hasFDerivWithinAt.fderivWithin hud]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, sub_apply, neg_apply, smul_apply, Complex.imCLM_apply,
    Complex.reCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, zero_smul,
    neg_zero, sub_zero, zero_sub, smul_eq_mul, mul_one, mul_zero, zero_apply]
  rw [(frame_equations c w ζ).1]
  exact inverse_complexFrame_flowStructure
    (smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero c)) (map_zero _)

/-- So it does in the coordinate of the half plane. -/
theorem linearPotential_flowStructure_stripMap (c : ReebChord K) {z : ℂ} (hz : z ∈ upperHalf)
    (h0 : z ≠ 0) : linearPotential flowStructure (stripMap c 0) upperHalf z = 0 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  have hud : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz
  have hl := (hasDerivAt_halfLog hz h0).hasFDerivAt.restrictScalars ℝ
  have hmap : stripMap c 0 = fun v => chordCylinder c (halfLog v) := by
    funext v
    simp [stripMap, stripLine, chordCylinder]
  set w := halfLog z
  set a := z⁻¹
  have hframe := ((hasFDerivAt_frame_chordCylinder c w).comp z hl).hasFDerivWithinAt
    (s := upperHalf)
  have hcyl := ((hasFDerivAt_chordCylinder c w).comp z hl).hasFDerivWithinAt (s := upperHalf)
  simp only [Function.comp_def] at hframe hcyl
  rw [linearPotential, hmap, hframe.fderivWithin hud, hcyl.fderivWithin hud]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply, sub_apply, neg_apply,
    smul_apply, Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul, one_mul,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_sub, zero_add,
    zero_apply]
  obtain ⟨e1, e2⟩ := frame_equations c w ζ
  set k := c.length / Real.pi
  set ρ := Real.exp (k * w.re)
  set J := flowStructure (chordCylinder c w)
  set DJ := fderiv ℝ flowStructure (chordCylinder c w)
    (complexFrame flowStructure (chordCylinder c w) ζ)
  set A := -(k • heightPart c.start.2 ζ) with hA
  set B := -((ρ * k) • lengthPart ζ) with hB
  have hs : ((k * a.re) • c.start.2, (ρ * (k * -a.im)) • c.start.2) =
      a.re • ((k • c.start.2, 0) : Phase) + -a.im • ((0 : Space), (ρ * k) • c.start.2) := by
    simp [smul_smul]
    constructor <;> ring_nf
  have key : -((k * a.im) • heightPart c.start.2 ζ) - (ρ * (k * a.re)) • lengthPart ζ +
      J (-((k * a.re) • heightPart c.start.2 ζ) - (ρ * (k * -a.im)) • lengthPart ζ) +
      DJ ((k * a.re) • c.start.2, (ρ * (k * -a.im)) • c.start.2) = 0 := by
    rw [hs, show -((k * a.re) • heightPart c.start.2 ζ) - (ρ * (k * -a.im)) • lengthPart ζ =
        a.re • A + -a.im • B by rw [hA, hB]; module,
      show -((k * a.im) • heightPart c.start.2 ζ) - (ρ * (k * a.re)) • lengthPart ζ =
        a.im • A + a.re • B by rw [hA, hB]; module,
      map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    calc _ = a.re • (B + J A + DJ (k • c.start.2, 0)) +
        a.im • (A - J B - DJ (0, (ρ * k) • c.start.2)) := by module
      _ = 0 := by rw [e1, e2, smul_zero, smul_zero, add_zero]
  rw [key]
  exact inverse_complexFrame_flowStructure
    (smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero c)) (map_zero _)

end KnotContact

end
