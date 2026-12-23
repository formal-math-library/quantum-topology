/-
Structures lifted from the space of lines, and the boundary planes at the ends of a chord.
-/
import Canon.KnotContact.ConormalDGA
import Canon.KnotContact.LinkOrientation
import Canon.Lemmas.KnotContact.FlowStructure
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Asymptotics

/-!
# The boundary planes of a chord of the link

A cylindrical structure that is lifted from the space of lines of the Reeb flow is carried along a
segment of the flow by the differential of the flow.  So in its complex frame the linearised
equation of the cylinder over the segment has no term of order zero, and the two ends have one
symplectic form and one radial vector.  For a chord of the link of a conormal torus and a fibre
sphere the boundary planes at the two ends are Lagrangian for this form, and if the chord is
nondegenerate, they meet in the multiples of the radial vector.

## Main results

* `KnotContact.linearPotential_flowCylinder`, `KnotContact.LinkChord.linearPotential_cylinder`:
  the term of order zero vanishes.
* `KnotContact.chordForm_reebFlow`, `KnotContact.inverse_radial_reebFlow`: the symplectic form and
  the radial vector along the flow.
* `KnotContact.LinkChord.chordForm_linkCondition_start`,
  `KnotContact.LinkChord.chordForm_linkCondition_finish`: the boundary planes are isotropic.
* `KnotContact.LinkChord.exists_eq_smul_radial`: they meet in the multiples of the radial vector.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

open FurtherNotions.ConormalCaps FurtherNotions.ConormalCone

variable {J : Phase → Phase →L[ℝ] Phase}

/-- A cylindrical structure on the horizontal vector of the covector. -/
theorem IsCylindrical.apply_covector (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) :
    J x (x.2, 0) = -(‖x.2‖ • ((0, x.2) : Phase)) := by
  have h1 : ((x.2, 0) : Phase) = ‖x.2‖ • J x (0, x.2) := by
    rw [hJ.apply_radial x hx, Prod.smul_mk, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),
      one_smul, smul_zero]
  rw [h1, map_smul, hJ.apply_apply x hx, smul_neg]

/-- The derivative of a cylindrical structure on the horizontal vector of the covector. -/
theorem IsCylindrical.fderiv_apply_covector (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0)
    (v : Phase) : fderiv ℝ J x v (x.2, 0) =
      -J x (v.2, 0) - ((‖x.2‖⁻¹ * ⟪x.2, v.2⟫) • ((0, x.2) : Phase) + ‖x.2‖ • (0, v.2)) := by
  have hopen : IsOpen {y : Phase | y.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hd : HasFDerivAt J (fderiv ℝ J x) x :=
    ((hJ.contDiffOn.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : HasDerivAt (fun τ : ℝ => x.2 + τ • v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add x.2
  have h1 : HasDerivAt (fun τ : ℝ => J (x + τ • v) (x.2 + τ • v.2, 0))
      (fderiv ℝ J x v (x.2, 0) + J x (v.2, 0)) 0 := by
    have h := (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).clm_apply
      (hp.prodMk (hasDerivAt_const (0 : ℝ) (0 : Space)))
    simpa [Function.comp_def] using h
  have hr : HasDerivAt (fun τ : ℝ => ‖x.2 + τ • v.2‖) (‖x.2‖⁻¹ * ⟪x.2, v.2⟫) 0 := by
    have h := (hp.norm_sq).sqrt (by simpa using hx)
    rw [show (fun τ : ℝ => √(‖x.2 + τ • v.2‖ ^ 2)) = fun τ => ‖x.2 + τ • v.2‖ from
      funext fun τ => Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]
    field_simp
  have h2 : HasDerivAt (fun τ : ℝ => J (x + τ • v) (x.2 + τ • v.2, 0))
      (-((‖x.2‖⁻¹ * ⟪x.2, v.2⟫) • ((0, x.2) : Phase) + ‖x.2‖ • (0, v.2))) 0 := by
    have he : (fun τ : ℝ => J (x + τ • v) (x.2 + τ • v.2, 0)) =ᶠ[nhds 0]
        fun τ => -(‖x.2 + τ • v.2‖ • ((0, x.2 + τ • v.2) : Phase)) := by
      filter_upwards [hp.continuousAt.eventually_ne (by simpa using hx)] with τ hτ
      exact hJ.apply_covector (x := x + τ • v) hτ
    refine ((hr.smul ((hasDerivAt_const (0 : ℝ) (0 : Space)).prodMk hp)).neg.congr_deriv
      ?_).congr_of_eventuallyEq he
    simp [add_comm]
  rw [eq_sub_of_add_eq (h1.unique h2)]
  abel

/-- The imaginary part of a vector, across a covector and along it. -/
theorem horizontalIm_eq (u : Space) (ζ : Vec) :
    horizontalIm ζ = heightPart u ζ + ⟪u, (horizontalIm ζ).1⟫ • ((u, 0) : Phase) := by
  rw [heightPart_apply]
  refine Prod.ext ?_ ?_
  · simp
  · simp [horizontalIm]

/-- The part of the imaginary part across a covector of length one is in the contact plane. -/
theorem heightPart_mem_contactSpace {x : Phase} (hx : ‖x.2‖ = 1) (ζ : Vec) :
    heightPart x.2 ζ ∈ contactSpace x := by
  rw [heightPart_apply]
  constructor
  · simp [inner_sub_right, real_inner_smul_right, hx]
  · simp

section Flow

variable (hJ : IsCylindrical J) (hl : IsLifted J) {x : Phase} (hx : ‖x.2‖ = 1) (T : ℝ)
include hJ hl hx

/-- **The complex frame along a cylinder** is that at its beginning, carried by the differential of
the flow across the covector and scaled with the covector. -/
theorem complexFrame_flowCylinder (w : ℂ) (ζ : Vec) : complexFrame J (flowCylinder x T w) ζ =
    ((complexFrame J x ζ).1 + (w.im / Real.pi * T) •
        ((complexFrame J x ζ).2 - ⟪x.2, (complexFrame J x ζ).2⟫ • x.2),
      Real.exp (T / Real.pi * w.re) • (complexFrame J x ζ).2) := by
  have hu0 : x.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hx])
  set ρ := Real.exp (T / Real.pi * w.re)
  set τ := w.im / Real.pi * T
  set h := heightPart x.2 ζ with hh
  set t := ⟪x.2, (horizontalIm ζ).1⟫
  have hρ : 0 < ρ := Real.exp_pos _
  have hm : h ∈ contactSpace x := heightPart_mem_contactSpace hx ζ
  have hv : h.2 = 0 := by simp [hh, heightPart_apply]
  have hy : flowCylinder x T w = ((reebFlow τ x).1, ρ • (reebFlow τ x).2) := rfl
  have hβ : ⟪x.2, (J x h).2⟫ = 0 := (hJ.mapsTo_contact _ hu0 _ hm).2
  have h1 : J (flowCylinder x T w) h = ((J x h).1 + τ • (J x h).2, ρ • (J x h).2) := by
    have h2 := hJ.apply_scale (reebFlow τ x) ρ hu0 hρ h
    have h3 := hl τ x hx h hm
    have h4 : reebFlow τ h = h := Prod.ext (by simp [reebFlow, hv]) rfl
    rw [h4] at h3
    rwa [h3, hv, smul_zero, ← hv, ← hy] at h2
  have h5 (r : ℝ) (hr : 0 < r) (y : Phase) (hr' : y.2 = r • x.2) :
      J y (x.2, 0) = -(r • ((0, x.2) : Phase)) := by
    have h6 := hJ.apply_covector (x := y) (hr' ▸ smul_ne_zero hr.ne' hu0)
    rw [hr', norm_smul, hx, mul_one, Real.norm_of_nonneg hr.le,
      show ((r • x.2, 0) : Phase) = r • ((x.2, 0) : Phase) by simp, map_smul] at h6
    exact smul_right_injective _ hr.ne' (h6.trans (by simp))
  have h7 : complexFrame J x ζ =
      ((horizontalRe ζ).1 + (J x h).1, (J x h).2 - t • x.2) := by
    refine (congrArg (horizontalRe ζ + J x ·) (horizontalIm_eq x.2 ζ)).trans ?_
    rw [map_add, map_smul, h5 1 one_pos x (one_smul ℝ _).symm]
    refine Prod.ext ?_ ?_ <;> simp [horizontalRe, sub_eq_add_neg, h, t]
  have h8 : ⟪x.2, (complexFrame J x ζ).2⟫ = -t := by
    simp [h7, inner_sub_right, hβ, real_inner_smul_right, hx]
  refine (congrArg (horizontalRe ζ + J (flowCylinder x T w) ·) (horizontalIm_eq x.2 ζ)).trans ?_
  rw [h8, h7, map_add, map_smul, h1, h5 ρ hρ _ rfl]
  refine Prod.ext ?_ ?_
  · simp [add_assoc]
  · simp [horizontalRe, smul_comm ρ t, sub_eq_add_neg, t]

/-- The derivative of the complex frame along a cylinder. -/
private theorem hasFDerivAt_complexFrame (w : ℂ) : ∃ A B : Vec →L[ℝ] Phase,
    (∀ ζ, A ζ = ((complexFrame J x ζ).2 - ⟪x.2, (complexFrame J x ζ).2⟫ • x.2, 0)) ∧
    (∀ ζ, B ζ = (0, (complexFrame J x ζ).2)) ∧
    HasFDerivAt (fun v => complexFrame J (flowCylinder x T v))
      (((T / Real.pi) • Complex.imCLM).smulRight A +
        (Real.exp (T / Real.pi * w.re) • (T / Real.pi) • Complex.reCLM).smulRight B) w := by
  let M : Vec →L[ℝ] Space := (ContinuousLinearMap.snd ℝ Space Space).comp (complexFrame J x)
  let A : Vec →L[ℝ] Phase := (ContinuousLinearMap.inl ℝ Space Space).comp
    (M - ((innerSL ℝ x.2).comp M).smulRight x.2)
  let B : Vec →L[ℝ] Phase := (ContinuousLinearMap.inr ℝ Space Space).comp M
  refine ⟨A, B, fun ζ => rfl, fun ζ => rfl, ?_⟩
  have him : HasFDerivAt (fun v : ℂ => v.im / Real.pi * T) ((T / Real.pi) • Complex.imCLM) w := by
    refine ((Complex.imCLM.hasFDerivAt (x := w)).const_mul (T / Real.pi)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => ?_)
    simp
    ring
  refine (((him.smul_const A).const_add ((ContinuousLinearMap.inl ℝ Space Space).comp
    ((ContinuousLinearMap.fst ℝ Space Space).comp (complexFrame J x)))).add
    ((((Complex.reCLM.hasFDerivAt (x := w)).const_mul (T / Real.pi)).exp).smul_const B)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  refine ContinuousLinearMap.ext fun ζ => ?_
  rw [complexFrame_flowCylinder hJ hl hx]
  refine Prod.ext ?_ ?_ <;> simp [A, B, M]

/-- **The term of order zero vanishes** along the cylinder over a segment of the flow. -/
theorem linearPotential_flowCylinder {w : ℂ} (hw : w ∈ endStrip) :
    linearPotential J (flowCylinder x T) endStrip w = 0 := by
  obtain ⟨A, B, hA, hB, hF⟩ := hasFDerivAt_complexFrame hJ hl hx T w
  have hud := uniqueDiffOn_endStrip w hw
  set y := flowCylinder x T w with hy
  set ρ := Real.exp (T / Real.pi * w.re)
  have hρ : 0 < ρ := Real.exp_pos _
  have hy2 : y.2 = ρ • x.2 := rfl
  have hyn : ‖y.2‖ = ρ := norm_flowCylinder hx T w
  have hy0 : y.2 ≠ 0 := norm_ne_zero_iff.1 (hyn ▸ hρ.ne')
  refine ContinuousLinearMap.ext fun ζ => ?_
  have hV : (complexFrame J y ζ).2 = ρ • (complexFrame J x ζ).2 := by
    rw [hy, complexFrame_flowCylinder hJ hl hx]
  have h1 : J y (x.2, 0) = -(ρ • ((0, x.2) : Phase)) := by
    have h2 := hJ.apply_covector hy0
    rw [hyn, hy2, show ((ρ • x.2, 0) : Phase) = ρ • ((x.2, 0) : Phase) by simp, map_smul] at h2
    exact smul_right_injective _ hρ.ne' (h2.trans (by simp))
  have h2 := hJ.fderiv_apply_covector hy0 (complexFrame J y ζ)
  rw [hyn, hV, hy2] at h2
  rw [linearPotential, hF.hasFDerivWithinAt.fderivWithin hud,
    ((contDiff_flowCylinder x T).differentiable (by simp) w).fderivWithin hud]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, zero_smul, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, map_smul, hA, hB,
    fderiv_flowCylinder]
  refine (congrArg _ ?_).trans (map_zero _)
  have e₁ (a : ℝ) (v : Space) : ((a • v, 0) : Phase) = a • (v, 0) := by simp
  have e₂ (a : ℝ) (v : Space) : ((0, a • v) : Phase) = a • (0, v) := by simp
  have e₃ (v : Space) : ((v - ⟪x.2, v⟫ • x.2, 0) : Phase) = (v, 0) - ⟪x.2, v⟫ • (x.2, 0) := by simp
  rw [e₁, e₁, e₂, e₂, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right] at h2
  rw [← hy, e₁, e₃, map_smul, map_sub, map_smul, h1, (eq_inv_smul_iff₀ hρ.ne').2 h2]
  match_scalars <;> field_simp <;> ring

/-- Along the flow the complex frame is carried by its differential across the covector. -/
theorem complexFrame_reebFlow (ζ : Vec) : complexFrame J (reebFlow T x) ζ =
    ((complexFrame J x ζ).1 + T •
      ((complexFrame J x ζ).2 - ⟪x.2, (complexFrame J x ζ).2⟫ • x.2), (complexFrame J x ζ).2) := by
  have h : flowCylinder x T (Real.pi * Complex.I) = reebFlow T x := by
    simp [flowCylinder, reebFlow, Real.pi_ne_zero]
  rw [← h, complexFrame_flowCylinder hJ hl hx]
  simp [Real.pi_ne_zero]

/-- **Along the flow the symplectic form is the same.** -/
theorem chordForm_reebFlow : chordForm J (reebFlow T x) = chordForm J x := by
  ext v w
  simp only [chordForm_apply, complexFrame_reebFlow hJ hl hx, liouvillePairing, inner_add_right,
    inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm _ x.2, real_inner_comm _ x.2, real_inner_comm (complexFrame J x w).2]
  ring

/-- **Along the flow the radial vector is the same.** -/
theorem inverse_radial_reebFlow :
    (complexFrame J (reebFlow T x)).inverse (0, x.2) = (complexFrame J x).inverse (0, x.2) := by
  have h0 : x.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hx])
  refine inverse_eq_of_bijective (bijective_complexFrame hJ (x := reebFlow T x) h0) ?_
  obtain ⟨ζ, hζ⟩ := (bijective_complexFrame hJ h0).surjective (0, x.2)
  rw [inverse_eq_of_bijective (bijective_complexFrame hJ h0) hζ, complexFrame_reebFlow hJ hl hx, hζ]
  simp [hx]

end Flow

variable {K : SpaceKnot} {p : Space}

/-- The velocity of the knot at a point of the unit conormal lift. -/
private theorem velocity {x : Phase} (hx : x ∈ unitConormal K) :
    ⟪x.2, deriv (K 0) (parameter K x.1)⟫ = 0 ∧ deriv (K 0) (parameter K x.1) ≠ 0 := by
  obtain ⟨s, hs, -, h⟩ := hx
  rw [← hs, (deriv_parameter K s).1]
  exact ⟨h, K.deriv_ne_zero 0 s⟩

/-- The tangent vectors of the cone over the unit conormal lift. -/
private theorem coneFrame_tangent {x : Phase} (hx : x ∈ unitConormal K) (v : Fin 3 → ℝ) :
    (coneFrame K x v).1 = v 0 • deriv (K 0) (parameter K x.1) ∧
      ⟪deriv (K 0) (parameter K x.1), (coneFrame K x v).2⟫ =
        -(v 0 * ⟪x.2, deriv (deriv (K 0)) (parameter K x.1)⟫) := by
  obtain ⟨h1, h2⟩ := velocity hx
  rw [coneFrame_eq (mem_of_mem_unitConormal hx)]
  set γ := deriv (K 0) (parameter K x.1)
  have h3 : ⟪γ, cross (‖γ‖⁻¹ • γ) x.2⟫ = 0 := by
    simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have h4 : ⟪γ, γ⟫ ≠ 0 := inner_self_ne_zero.2 h2
  rw [real_inner_comm] at h1
  simp only [Fin.sum_univ_three, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
    inner_add_right, real_inner_smul_right, h3, h1, true_and]
  field_simp
  ring

/-- The frame of the cone over the link is isotropic. -/
theorem liouvillePairing_linkFrame (x : Phase) (v w : Fin 3 → ℝ) :
    liouvillePairing (linkFrame K p x v) (linkFrame K p x w) = 0 := by
  unfold linkFrame
  split_ifs
  · simp [liouvillePairing]
  · by_cases hx : x ∈ conormalCone K
    · exact liouvillePairing_coneFrame hx v w
    · simp [coneFrame, hx, liouvillePairing]

/-- The radial vector is tangent to the cone over the link. -/
theorem exists_linkFrame_eq_radial {x : Phase} (hx : x ∈ unitConormal K ∪ unitFibre p) :
    ∃ v, linkFrame K p x v = (0, x.2) := by
  unfold linkFrame
  split_ifs with h
  · have hn : ‖x.2‖ = 1 := by
      rcases hx with ⟨s, -, h, -⟩ | h
      exacts [h, h.2]
    refine ⟨fun i => -x.2 i, Prod.ext (by simp) ?_⟩
    ext i
    simp [hn]
  · refine ⟨Pi.single 2 1, ?_⟩
    rw [coneFrame_eq (mem_of_mem_unitConormal (hx.resolve_right fun h' => h h'.1))]
    simp [Fin.sum_univ_three]

namespace LinkChord

variable (c : LinkChord K p)

/-- Turned about, the cylinder over a chord is that over the flow backwards from its end. -/
theorem cylinder_true : c.cylinder true = flowCylinder c.finish (-c.length) := by
  funext w
  refine Prod.ext ?_ ?_
  · simp [cylinder, flowCylinder, finish, reebFlow, sub_div, Real.pi_ne_zero]
    module
  · simp [cylinder, flowCylinder, finish, reebFlow]
    ring_nf

variable (hJ : IsCylindrical J) (hl : IsLifted J)
include hJ hl

/-- **The term of order zero vanishes** along the cylinder over a chord. -/
theorem linearPotential_cylinder (b : Bool) {w : ℂ} (hw : w ∈ endStrip) :
    linearPotential J (c.cylinder b) endStrip w = 0 := by
  cases b
  · exact linearPotential_flowCylinder hJ hl c.norm_start _ hw
  · rw [c.cylinder_true]
    exact linearPotential_flowCylinder hJ hl (x := c.finish) c.norm_start _ hw

omit hl in
private theorem complexFrame_linkCondition {x : Phase} (hx : x.2 ≠ 0) (v : Fin 3 → ℝ) :
    complexFrame J x (linkCondition K p J x v) = linkFrame K p x v := by
  have h : (complexFrame J x).IsInvertible := ⟨(LinearEquiv.ofBijective
    (complexFrame J x).toLinearMap (bijective_complexFrame hJ hx)).toContinuousLinearEquiv, rfl⟩
  exact h.self_apply_inverse _

omit hJ hl in
private theorem covector_ne_zero : c.start.2 ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [c.norm_start])

omit hl in
/-- **The boundary plane at the start of a chord is isotropic.** -/
theorem chordForm_linkCondition_start (v w : Fin 3 → ℝ) : chordForm J c.start
    (linkCondition K p J c.start v) (linkCondition K p J c.start w) = 0 := by
  rw [chordForm_apply, complexFrame_linkCondition hJ c.covector_ne_zero,
    complexFrame_linkCondition hJ c.covector_ne_zero, liouvillePairing_linkFrame]

/-- **The boundary plane at the end of a chord is isotropic** for the form at the start. -/
theorem chordForm_linkCondition_finish (v w : Fin 3 → ℝ) : chordForm J c.start
    (linkCondition K p J c.finish v) (linkCondition K p J c.finish w) = 0 := by
  have h : c.finish.2 ≠ 0 := c.covector_ne_zero
  rw [← chordForm_reebFlow hJ hl c.norm_start c.length]
  change chordForm J c.finish _ _ = 0
  rw [chordForm_apply, complexFrame_linkCondition hJ h, complexFrame_linkCondition hJ h,
    liouvillePairing_linkFrame]

omit hJ hl in
/-- The radial vector is in the boundary plane at the start of a chord. -/
theorem radial_mem_range_start : c.radial J ∈ Set.range (linkCondition K p J c.start) := by
  obtain ⟨v, hv⟩ := exists_linkFrame_eq_radial c.start_mem
  exact ⟨v, by rw [linkCondition, ContinuousLinearMap.comp_apply, hv, radial]⟩

/-- The radial vector is in the boundary plane at the end of a chord. -/
theorem radial_mem_range_finish : c.radial J ∈ Set.range (linkCondition K p J c.finish) := by
  obtain ⟨v, hv⟩ := exists_linkFrame_eq_radial c.finish_mem
  refine ⟨v, ?_⟩
  rw [radial, ← inverse_radial_reebFlow hJ hl c.norm_start c.length]
  exact congrArg (complexFrame J c.finish).inverse hv

end LinkChord

/-- A tangent vector of the cone at a point of the knot that the flow carries to the fibre over `p`
is vertical. -/
private theorem fst_eq_zero_of_fibre (h : HasMorseLinkChords K p) {x : Phase}
    (hx : x ∈ unitConormal K) {τ : ℝ} (hp : x.1 + τ • x.2 = p) (v : Fin 3 → ℝ)
    (hv : (coneFrame K x v).1 + τ •
      ((coneFrame K x v).2 - ⟪x.2, (coneFrame K x v).2⟫ • x.2) = 0) :
    (coneFrame K x v).1 = 0 := by
  obtain ⟨h1, h2⟩ := coneFrame_tangent hx v
  obtain ⟨h3, -⟩ := velocity hx
  have h4 : x.1 - p = -(τ • x.2) := by rw [← hp]; abel
  have h5 : footHessian K p x.1 ≠ 0 := by
    obtain ⟨s, hs, -, hn⟩ := id hx
    rw [← hs] at h4 ⊢
    exact h.mixed s (by rw [h4, inner_neg_left, real_inner_smul_left, hn, mul_zero, neg_zero])
  have h6 := congrArg (fun y => ⟪deriv (K 0) (parameter K x.1), y⟫) hv
  simp only [h1, inner_add_right, inner_sub_right, real_inner_smul_right, h2, inner_zero_right,
    real_inner_comm x.2, h3] at h6
  have h7 : v 0 * footHessian K p x.1 = 0 := by
    rw [footHessian, h4, inner_neg_left, real_inner_smul_left]
    linear_combination h6
  rw [h1, (mul_eq_zero.1 h7).resolve_right h5, zero_smul]

/-- Tangent vectors of the cone at the two ends of a nondegenerate chord of the knot, one carried to
the other by the flow, are vertical. -/
private theorem fst_eq_zero_of_pure {c : ReebChord K} (hc : c.hessian.det ≠ 0) {v w : Fin 3 → ℝ}
    (h : coneFrame K c.finish v = ((coneFrame K c.start w).1 + c.length •
      ((coneFrame K c.start w).2 - ⟪c.start.2, (coneFrame K c.start w).2⟫ • c.start.2),
        (coneFrame K c.start w).2)) :
    (coneFrame K c.start w).1 = 0 ∧ (coneFrame K c.finish v).1 = 0 := by
  obtain ⟨h1, h2⟩ := coneFrame_tangent c.start_mem w
  obtain ⟨h3, h4⟩ := coneFrame_tangent (x := c.finish) c.finish_mem v
  obtain ⟨h5, -⟩ := velocity c.start_mem
  obtain ⟨h6, -⟩ := velocity (x := c.finish) c.finish_mem
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
  have hd : c.start.1 - c.finish.1 = -(c.length • c.start.2) := by
    simp [ReebChord.finish, reebFlow]
  change ⟪c.start.2, _⟫ = 0 at h6
  have hf : c.finish.2 = c.start.2 := rfl
  dsimp only at e1 e2
  rw [e2, hf] at h4
  rw [h1, h3] at e1 ⊢
  simp only [ReebChord.hessian, hd, inner_neg_left, real_inner_smul_left,
    Matrix.det_fin_two_of] at hc
  set γ := deriv (K 0) (parameter K c.start.1)
  set δ := deriv (K 0) (parameter K c.finish.1)
  have g1 := congrArg (fun y => ⟪γ, y⟫) e1
  have g2 := congrArg (fun y => ⟪δ, y⟫) e1
  rw [real_inner_comm] at h5 h6
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, h2, h4, h5, h6,
    real_inner_comm γ δ] at g1 g2
  generalize ⟪c.start.2, deriv (deriv (K 0)) (parameter K c.start.1)⟫ = a at *
  generalize ⟪c.start.2, deriv (deriv (K 0)) (parameter K c.finish.1)⟫ = b at *
  have k1 : w 0 = 0 := (mul_eq_zero.1 (?_ : w 0 * _ = 0)).resolve_right hc
  have k2 : v 0 = 0 := (mul_eq_zero.1 (?_ : v 0 * _ = 0)).resolve_right hc
  · simp [k1, k2]
  · linear_combination (⟪γ, γ⟫ - c.length * a) * g2 - ⟪γ, δ⟫ * g1
  · linear_combination ⟪γ, δ⟫ * g2 - (⟪δ, δ⟫ + c.length * b) * g1

/-- **The boundary planes at the ends of a nondegenerate chord meet in the multiples of the radial
vector.** -/
theorem LinkChord.exists_eq_smul_radial (hJ : IsCylindrical J) (hl : IsLifted J)
    (h : HasMorseLinkChords K p) (c : LinkChord K p) {v w : Fin 3 → ℝ}
    (e : linkCondition K p J c.finish v = linkCondition K p J c.start w) :
    ∃ a : ℝ, linkCondition K p J c.finish v = a • c.radial J := by
  have h0 := c.covector_ne_zero
  have e1 := complexFrame_linkCondition (K := K) (p := p) hJ (x := c.finish) h0 v
  have e2 := complexFrame_linkCondition (K := K) (p := p) hJ h0 w
  have e3 := complexFrame_reebFlow hJ hl c.norm_start c.length (linkCondition K p J c.start w)
  rw [e2] at e3
  rw [e] at e1 ⊢
  replace e3 := e1.symm.trans e3
  have hp {x : Phase} (hx : x.1 = p) (v : Fin 3 → ℝ) : (linkFrame K p x v).1 = 0 := by
    simp [linkFrame, hx]
  have hK {x : Phase} (hx : x ∈ unitConormal K) : linkFrame K p x = coneFrame K x := by
    obtain ⟨s, hs, -⟩ := hx
    exact if_neg (hs ▸ h.notMem s)
  have hV : (linkFrame K p c.start w).1 = 0 ∧ (linkFrame K p c.finish v).1 = 0 := by
    rcases c.start_mem with hs | hs <;> rcases c.finish_mem with hf | hf
    · rw [hK hs, hK (x := c.finish) hf] at e3 ⊢
      exact fst_eq_zero_of_pure (h.pure (c.toReebChord ⟨hs, hf⟩)) e3
    · have h1 := hp (x := c.finish) hf.1 v
      refine ⟨?_, h1⟩
      rw [e3, hK hs] at h1
      rw [hK hs]
      exact fst_eq_zero_of_fibre h hs hf.1 w h1
    · have h1 := hp hs.1 w
      refine ⟨h1, ?_⟩
      rw [hK (x := c.finish) hf] at e3 ⊢
      refine fst_eq_zero_of_fibre h (x := c.finish) hf (τ := -c.length) ?_ v ?_
      · simp [finish, reebFlow, hs.1]
      · rw [e3, h1]
        simp [finish, reebFlow]
    · exact ⟨hp hs.1 w, hp (x := c.finish) hf.1 v⟩
  have h1 := congrArg Prod.fst e3
  simp only [hV.1, hV.2, zero_add] at h1
  have h2 := sub_eq_zero.1 ((smul_eq_zero.1 h1.symm).resolve_left c.length_pos.ne')
  refine ⟨⟪c.start.2, (linkFrame K p c.start w).2⟫, ?_⟩
  rw [radial, ← map_smul]
  refine congrArg (complexFrame J c.start).inverse (Prod.ext ?_ h2)
  simpa using hV.1

end KnotContact

end
