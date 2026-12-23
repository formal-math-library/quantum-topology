/-
Forms that carry the linearised equation of a holomorphic map.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.Lines

/-!
# Linearised equations and forms

A form that intertwines an almost complex structure with another one carries the linearised
equation of a holomorphic map to that of its image, up to the exterior derivative of the form.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

/-- The equation `∂u/∂x + J ∂u/∂y = 0` on the half plane, linearised at the map `u`, on the field
`V` along it. -/
def linearisedAlong (J : Phase → Phase →L[ℝ] Phase) (u V : ℂ → Phase) (z : ℂ) : Phase :=
  fderivWithin ℝ V upperHalf z 1 + J (u z) (fderivWithin ℝ V upperHalf z I) +
    fderiv ℝ J (u z) (V z) (fderivWithin ℝ u upperHalf z I)

variable {J : Phase → Phase →L[ℝ] Phase} {x : Phase} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The exterior derivative of a form. -/
def formCurl (P : Phase → Phase →L[ℝ] E) (x v w : Phase) : E :=
  fderiv ℝ P x v w - fderiv ℝ P x w v

/-- A form that intertwines `J` with `A`, on the linearised equation at a vector `w` along a
holomorphic map with the derivatives `a` and `b`; the derivatives of `w` are `c` and `d`. -/
theorem apply_linearised_vector {P : Phase → Phase →L[ℝ] E} {A : Phase → E →L[ℝ] E}
    (hP : DifferentiableAt ℝ P x) (hA : DifferentiableAt ℝ A x) (hJ : DifferentiableAt ℝ J x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, P y (J y v) = A y (P y v)) {a b : Phase} (hab : a + J x b = 0)
    (w c d : Phase) : P x (c + J x d + fderiv ℝ J x w b) =
      fderiv ℝ P x a w + P x c + A x (fderiv ℝ P x b w + P x d) + fderiv ℝ A x w (P x b) +
        (formCurl P x w a + A x (formCurl P x w b)) := by
  have h1 : HasFDerivAt (fun y => P y (J y b)) _ x :=
    hP.hasFDerivAt.clm_apply (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const b x))
  have h2 : HasFDerivAt (fun y => A y (P y b)) _ x :=
    hA.hasFDerivAt.clm_apply (hP.hasFDerivAt.clm_apply (hasFDerivAt_const b x))
  have h3 := congrArg (· w) (h1.unique (h2.congr_of_eventuallyEq (h.mono fun y hy => hy b)))
  have h4 : J x b = -a := eq_neg_of_add_eq_zero_right hab
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply,
    map_zero, zero_add, h4, map_neg, neg_apply] at h3
  rw [map_add, map_add, h.self_of_nhds, eq_sub_of_add_eq h3, map_add (A x), formCurl, formCurl,
    map_sub (A x)]
  abel

variable {U W : ℂ → Phase} {z : ℂ}

/-- **A form that intertwines** the structures carries the linearised equation. -/
theorem apply_linearised {P : Phase → Phase →L[ℝ] E} {A : Phase → E →L[ℝ] E} (hz : z ∈ upperHalf)
    (hU : DifferentiableWithinAt ℝ U upperHalf z) (hW : DifferentiableWithinAt ℝ W upperHalf z)
    (hP : DifferentiableAt ℝ P (U z)) (hA : DifferentiableAt ℝ A (U z))
    (hJ : DifferentiableAt ℝ J (U z)) (h : ∀ᶠ y in 𝓝 (U z), ∀ v, P y (J y v) = A y (P y v))
    (hUJ : fderivWithin ℝ U upperHalf z 1 + J (U z) (fderivWithin ℝ U upperHalf z I) = 0) :
    P (U z) (linearisedAlong J U W z) =
      fderivWithin ℝ (fun z => P (U z) (W z)) upperHalf z 1 +
        A (U z) (fderivWithin ℝ (fun z => P (U z) (W z)) upperHalf z I) +
        fderiv ℝ A (U z) (W z) (P (U z) (fderivWithin ℝ U upperHalf z I)) +
        (formCurl P (U z) (W z) (fderivWithin ℝ U upperHalf z 1) +
          A (U z) (formCurl P (U z) (W z) (fderivWithin ℝ U upperHalf z I))) := by
  have h1 : HasFDerivWithinAt (fun z => P (U z) (W z)) _ upperHalf z :=
    (HasFDerivAt.comp_hasFDerivWithinAt (g := P) z hP.hasFDerivAt hU.hasFDerivWithinAt).clm_apply
      hW.hasFDerivWithinAt
  rw [h1.fderivWithin (uniqueDiffOn_upperHalf z hz), linearisedAlong,
    apply_linearised_vector hP hA hJ h hUJ]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    Function.comp_apply]
  abel

/-! ### The components off the contact planes -/

/-- The components of a vector in the directions of the symplectisation and of the Reeb field, as a
complex number. -/
def heightForm (x : Phase) : Phase →L[ℝ] ℂ :=
  ((‖x.2‖ ^ 2)⁻¹ • (innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ Space Space)).smulRight 1 +
    ((innerSL ℝ (direction x)).comp (ContinuousLinearMap.fst ℝ Space Space)).smulRight I

theorem heightForm_apply (x v : Phase) :
    heightForm x v = ((‖x.2‖ ^ 2)⁻¹ * ⟪x.2, v.2⟫ : ℝ) + ⟪direction x, v.1⟫ * I := by
  simp [heightForm]

theorem heightForm_re (x v : Phase) : (heightForm x v).re = (‖x.2‖ ^ 2)⁻¹ * ⟪x.2, v.2⟫ := by
  rw [heightForm_apply, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, add_zero]

theorem heightForm_im (x v : Phase) : (heightForm x v).im = ⟪direction x, v.1⟫ := by
  rw [heightForm_apply, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
    mul_one, zero_add]

theorem contDiffOn_heightForm : ContDiffOn ℝ ∞ heightForm {x | x.2 ≠ 0} := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  simp only [heightForm_apply]
  have h1 : ContDiffOn ℝ ∞ (fun x : Phase => (‖x.2‖ ^ 2)⁻¹ * ⟪x.2, v.2⟫) {x | x.2 ≠ 0} :=
    ((contDiff_snd.norm_sq ℝ).contDiffOn.inv fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx)).mul
      (contDiff_snd.inner ℝ contDiff_const).contDiffOn
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_direction.inner ℝ contDiffOn_const)).mul contDiffOn_const)

/-- A cylindrical structure is the multiplication by `i` in these components. -/
theorem IsCylindrical.heightForm_map (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (v : Phase) :
    heightForm x (J x v) = I * heightForm x v := by
  have h0 := norm_ne_zero_iff.2 hx
  rw [heightForm_apply, heightForm_apply, hJ.inner_apply_snd hx, direction, real_inner_smul_left,
    real_inner_smul_left, hJ.inner_apply_fst hx]
  have h1 : (‖x.2‖ ^ 2)⁻¹ * -(‖x.2‖ * ⟪x.2, v.1⟫) = -(‖x.2‖⁻¹ * ⟪x.2, v.1⟫) := by field_simp
  have h2 : ‖x.2‖⁻¹ * (‖x.2‖⁻¹ * ⟪x.2, v.2⟫) = (‖x.2‖ ^ 2)⁻¹ * ⟪x.2, v.2⟫ := by field_simp
  rw [h1, h2, mul_add, mul_left_comm, Complex.I_mul_I]
  push_cast
  ring

theorem differentiableAt_heightForm (hx : x.2 ≠ 0) : DifferentiableAt ℝ heightForm x :=
  (contDiffOn_heightForm.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
    hx)).differentiableAt (by simp)

/-- The vector with given components that does not move the line. -/
def heightVector (x : Phase) : ℂ →L[ℝ] Phase :=
  (Complex.imCLM.smulRight (direction x)).prod (Complex.reCLM.smulRight x.2)

theorem heightVector_apply (x : Phase) (h : ℂ) :
    heightVector x h = (h.im • direction x, h.re • x.2) :=
  rfl

theorem contDiffOn_heightVector : ContDiffOn ℝ ∞ heightVector {x | x.2 ≠ 0} :=
  contDiffOn_clm_apply.2 fun _ => (contDiffOn_const.smul contDiffOn_direction).prodMk
    (contDiffOn_const.smul contDiffOn_snd)

theorem heightForm_heightVector (hx : x.2 ≠ 0) (h : ℂ) : heightForm x (heightVector x h) = h := by
  have h0 := norm_ne_zero_iff.2 hx
  rw [heightForm_apply, heightVector_apply, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_direction hx, one_pow, mul_one,
    mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 h0), mul_one, Complex.re_add_im]

theorem fderiv_heightForm_apply (hx : x.2 ≠ 0) (v w : Phase) : fderiv ℝ heightForm x v w =
    ((‖x.2‖ ^ 2)⁻¹ * ⟪v.2, w.2⟫ - 2 * ((‖x.2‖ ^ 2)⁻¹) ^ 2 * (⟪x.2, v.2⟫ * ⟪x.2, w.2⟫) : ℝ) +
      ⟪(contactPart x v).2, w.1⟫ * I := by
  have h0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_direction hx
  have h1 : HasFDerivAt (fun y : Phase => (‖y.2‖ ^ 2)⁻¹) _ x :=
    (hasDerivAt_inv h0).comp_hasFDerivAt x (HasFDerivAt.norm_sq (hasFDerivAt_snd (p := x) (𝕜 := ℝ)))
  have h2 : HasFDerivAt (fun y : Phase => ⟪y.2, w.2⟫)
      ((innerSL ℝ w.2).comp (ContinuousLinearMap.snd ℝ Space Space)) x :=
    (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (.of_forall fun y =>
      real_inner_comm _ _)
  have h3 : HasFDerivAt (fun y : Phase => ⟪direction y, w.1⟫) ((innerSL ℝ w.1).comp D) x :=
    ((innerSL ℝ w.1).hasFDerivAt.comp x hD).congr_of_eventuallyEq (.of_forall fun y =>
      real_inner_comm _ _)
  have h4 := (Complex.ofRealCLM.hasFDerivAt.comp x (h1.mul h2)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp x h3).mul_const I)
  have h5 := (differentiableAt_heightForm hx).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h6 := congrArg (· v) (h5.unique (h4.congr_of_eventuallyEq (.of_forall fun y =>
    heightForm_apply y w)))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply,
    map_zero, zero_add] at h6
  rw [h6, real_inner_comm w.2 v.2, real_inner_comm w.1]
  simp [hDv]
  ring

/-- The exterior derivative of the components vanishes on these vectors. -/
theorem formCurl_heightForm (hx : x.2 ≠ 0) (h : ℂ) (w : Phase) :
    formCurl heightForm x (heightVector x h) w = 0 := by
  have h0 := norm_ne_zero_iff.2 hx
  have h1 : (contactPart x (heightVector x h)).2 = 0 := by
    simp only [contactPart, heightVector_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    match_scalars
    field_simp
    ring
  have h2 : ⟪(contactPart x w).2, direction x⟫ = 0 :=
    (real_inner_comm _ _).trans (contactPart_mem hx w).2
  rw [formCurl, fderiv_heightForm_apply hx, fderiv_heightForm_apply hx, h1]
  simp [heightVector_apply, real_inner_smul_right, h2, real_inner_comm w.2]
  ring

/-- **Fields that do not move the lines** along a holomorphic map: the linearised equation is that
of a complex function. -/
theorem IsCylindrical.heightForm_linearisedAlong (hJ : IsCylindrical J) (hz : z ∈ upperHalf)
    (hU : DifferentiableWithinAt ℝ U upperHalf z) (h0 : (U z).2 ≠ 0)
    (hUJ : fderivWithin ℝ U upperHalf z 1 + J (U z) (fderivWithin ℝ U upperHalf z I) = 0)
    {h : ℂ → ℂ} (hh : DifferentiableWithinAt ℝ h upperHalf z) :
    heightForm (U z) (linearisedAlong J U (fun z => heightVector (U z) (h z)) z) =
      fderivWithin ℝ h upperHalf z 1 + I * fderivWithin ℝ h upperHalf z I := by
  have ho : ∀ᶠ y in 𝓝 (U z), y.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds h0
  have hW : DifferentiableWithinAt ℝ (fun z => heightVector (U z) (h z)) upperHalf z := by
    refine DifferentiableWithinAt.prodMk (DifferentiableWithinAt.fun_smul ?_ ?_)
      (DifferentiableWithinAt.fun_smul ?_ hU.snd)
    · exact Complex.imCLM.differentiableAt.comp_differentiableWithinAt z hh
    · exact ((contDiffOn_direction.contDiffAt ho).differentiableAt
        (by simp)).comp_differentiableWithinAt z hU
    · exact Complex.reCLM.differentiableAt.comp_differentiableWithinAt z hh
  have h1 := apply_linearised (A := fun _ => ContinuousLinearMap.mul ℝ ℂ I) hz hU hW
    (differentiableAt_heightForm h0) (differentiableAt_const _)
    ((hJ.contDiffOn.contDiffAt ho).differentiableAt (by simp))
    (ho.mono fun y hy v => by simp [hJ.heightForm_map hy]) hUJ
  have h2 : (fun z => heightForm (U z) (heightVector (U z) (h z))) =ᶠ[𝓝[upperHalf] z] h := by
    filter_upwards [hU.continuousWithinAt.snd.eventually_ne h0] with w hw
      using heightForm_heightVector hw _
  rw [h1, h2.fderivWithin_eq (heightForm_heightVector h0 _), formCurl_heightForm h0,
    formCurl_heightForm h0]
  simp

end KnotContact

end
