/-
The linearised equation along a disc that lies in the plane over a line of the Reeb flow.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Cokernel
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ContactPart
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs

/-!
# Velocities of flat discs

A disc that lies in the plane over a line of the Reeb flow has velocities in two directions: the
line may move, and the disc may move in the plane.  The linearised equation splits.  The velocity of
the line is a map to a symplectic vector space, holomorphic for a structure that varies with the
point; the velocity in the plane is a holomorphic function.

## Main definitions

* `KnotContact.lineVelocity`: the velocity of the line beneath a moving point.
* `KnotContact.planeVelocity`: the velocity of a point in the plane over the line.

## Main results

* `KnotContact.IsCylindrical.liouvillePairing_lineVelocity_pos`: the velocity of the line has
  positive energy.
* `KnotContact.IsCylindrical.differentiableAt_planeVelocity`: the velocity in the plane is
  holomorphic.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {J : Phase → Phase →L[ℝ] Phase}

/-- The derivative of a cylindrical structure at the vectors of the plane over a line. -/
theorem IsCylindrical.fderiv_apply_reebPlane (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0)
    (v : Phase) (a b : ℝ) : fderiv ℝ J x v (a • x.2, b • x.2) + J x (a • v.2, b • v.2) =
      ((b * ‖x.2‖⁻¹) • v.2 - (b * ⟪x.2, v.2⟫ * ‖x.2‖⁻¹ ^ 3) • x.2,
        -((a * ‖x.2‖) • v.2) - (a * ⟪x.2, v.2⟫ * ‖x.2‖⁻¹) • x.2) := by
  have hn := norm_ne_zero_iff.2 hx
  have hc : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : HasDerivAt (fun t : ℝ => x.2 + t • v.2) v.2 0 := hc.snd
  have hJc : HasDerivAt (fun t : ℝ => J (x + t • v)) (fderiv ℝ J x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := J) 0 (by
      rw [zero_smul, add_zero]
      exact ((hJ.contDiffOn.contDiffAt ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds
        hx)).differentiableAt (by simp)).hasFDerivAt) hc
  have h1 := hJc.clm_apply ((hp.const_smul a).prodMk (hp.const_smul b))
  have hnorm : HasDerivAt (fun t : ℝ => ‖x.2 + t • v.2‖) (⟪x.2, v.2⟫ * ‖x.2‖⁻¹) 0 := by
    have h1 := hp.norm_sq.sqrt (by simpa using hn)
    simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h1
    convert! h1 using 1
    field_simp
  have h2 := (((hnorm.fun_inv (by simpa using hn)).const_mul b).smul hp).prodMk
    (((hnorm.const_mul a).smul hp).neg)
  have h3 := h1.unique (h2.congr_of_eventuallyEq ?_)
  · simp only [Pi.smul_apply, zero_smul, add_zero] at h3
    rw [h3]
    refine Prod.ext ?_ ?_
    · match_scalars <;> field_simp
    · match_scalars <;> field_simp
  · filter_upwards [hp.continuousAt.eventually_ne (by simpa using hx)] with t ht
    refine (hJ.apply_reebPlane (x := x + t • v) ht a b).trans (Prod.ext rfl ?_)
    exact neg_smul _ _

/-- The velocity of the line of the flow beneath a moving point. -/
def lineVelocity (x₀ y : Phase) : Phase →L[ℝ] Phase :=
  (contactPart x₀).comp ((ContinuousLinearMap.fst ℝ Space Space -
    (⟪x₀.2, y.1 - x₀.1⟫ * ‖y.2‖⁻¹) • ContinuousLinearMap.snd ℝ Space Space).prod
      (‖y.2‖⁻¹ • ContinuousLinearMap.snd ℝ Space Space))

variable {x₀ y v w : Phase} {u V : ℂ → Phase} {z : ℂ}

theorem lineVelocity_apply (y v : Phase) : lineVelocity x₀ y v =
    (orthogonalPart x₀.2 v.1 - (⟪x₀.2, y.1 - x₀.1⟫ * ‖y.2‖⁻¹) • orthogonalPart x₀.2 v.2,
      ‖y.2‖⁻¹ • orthogonalPart x₀.2 v.2) := by
  simp [lineVelocity, contactPart_apply]

theorem lineVelocity_scaleFibre {c : ℝ} (hc : 0 < c) (y v : Phase) :
    lineVelocity x₀ (scaleFibre c y) (scaleFibre c v) = lineVelocity x₀ y v := by
  simp [lineVelocity_apply, scaleFibre, norm_smul, abs_of_pos hc, smul_smul, mul_assoc,
    inv_mul_cancel₀ hc.ne']

theorem contDiffOn_lineVelocity : ContDiffOn ℝ ∞ (lineVelocity x₀) {y | y.2 ≠ 0} := by
  have h : ContDiffOn ℝ ∞ (fun y : Phase => ‖y.2‖⁻¹) {y | y.2 ≠ 0} :=
    (contDiffOn_snd.norm ℝ fun _ hy => hy).inv fun _ hy => norm_ne_zero_iff.2 hy
  refine contDiffOn_clm_apply.2 fun v => ?_
  simp only [lineVelocity_apply]
  exact (contDiffOn_const.sub (((contDiffOn_const.inner ℝ (contDiffOn_fst.sub
    contDiffOn_const)).mul h).smul contDiffOn_const)).prodMk (h.smul contDiffOn_const)

/-- The line beneath a point of the plane over it does not move when the point moves in it. -/
theorem lineVelocity_eq_zero (h₀ : x₀.2 ≠ 0) {v : Phase} (hv : v ∈ reebPlane x₀) (y : Phase) :
    lineVelocity x₀ y v = 0 := by
  have h := (contactPart_eq_zero_iff h₀).2 hv
  rw [contactPart_apply, Prod.mk_eq_zero] at h
  simp [lineVelocity_apply, h.1, h.2]

/-- The velocities of lines beneath vectors that do not move along the line. -/
theorem liouvillePairing_lineVelocity (h₀ : ‖x₀.2‖ = 1) (hv : ⟪x₀.2, v.1⟫ = 0)
    (hw : ⟪x₀.2, w.1⟫ = 0) : liouvillePairing (lineVelocity x₀ y v) (lineVelocity x₀ y w) =
      ‖y.2‖⁻¹ * liouvillePairing v w := by
  simp only [lineVelocity_apply, orthogonalPart_apply, liouvillePairing, hv, hw, h₀]
  simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hv, hw, h₀,
    real_inner_comm x₀.2, real_inner_comm v.2 w.2]
  ring

/-- **The lines beneath a disc.**  A solution of the linearised equation of a disc in the plane over
a line of the flow moves the line holomorphically. -/
theorem IsCylindrical.liouvillePairing_lineVelocity_pos (hJ : IsCylindrical J) (h₀ : ‖x₀.2‖ = 1)
    (hu : DifferentiableAt ℝ u z) (hz : (u z).2 ≠ 0)
    (hl : ∀ᶠ w in 𝓝 z, (u w).2 = ‖(u w).2‖ • x₀.2)
    (hol : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (hr : fderiv ℝ u z Complex.I ∈ reebPlane (u z)) (hV : DifferentiableAt ℝ V z)
    (hE : fderiv ℝ V z 1 + J (u z) (fderiv ℝ V z Complex.I) +
      fderiv ℝ J (u z) (V z) (fderiv ℝ u z Complex.I) = 0)
    (h : fderiv ℝ (fun w => lineVelocity x₀ (u w) (V w)) z ≠ 0) :
    0 < liouvillePairing (fderiv ℝ (fun w => lineVelocity x₀ (u w) (V w)) z 1)
      (fderiv ℝ (fun w => lineVelocity x₀ (u w) (V w)) z Complex.I) := by
  obtain ⟨a, b, hI, h1⟩ := exists_fderiv_of_mem_reebPlane hJ hz hol hr
  set X : ℂ → Phase := fun w => lineVelocity x₀ (u w) (V w) with hX
  set P := orthogonalPart x₀.2
  set s : ℂ → ℝ := fun w => ⟪x₀.2, (u w).1 - x₀.1⟫
  set r : ℂ → ℝ := fun w => ⟪x₀.2, (u w).2⟫
  set N := ‖(u z).2‖ with hN
  have hN0 : 0 < N := norm_pos_iff.2 hz
  have hee : ⟪x₀.2, x₀.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have hr' : ∀ᶠ w in 𝓝 z, r w = ‖(u w).2‖ := hl.mono fun w hw => by
    change ⟪x₀.2, (u w).2⟫ = _
    conv_lhs => rw [hw, real_inner_smul_right, hee, mul_one]
  have hXd : DifferentiableAt ℝ X z :=
    (((contDiffOn_lineVelocity.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds
      hz)).differentiableAt (by simp)).comp z hu).clm_apply hV
  have hV1 : (fun w => P (V w).1) =ᶠ[𝓝 z] fun w => (X w).1 + s w • (X w).2 :=
    .of_forall fun w => by
      simp [hX, lineVelocity_apply, smul_smul, s, P]
  have hV2 : (fun w => P (V w).2) =ᶠ[𝓝 z] fun w => r w • (X w).2 := by
    filter_upwards [hr', hu.continuousAt.snd.eventually_ne hz] with w hw hw'
    simp [hX, lineVelocity_apply, hw, hw', P]
  have hs := ((hasFDerivAt_const x₀.2 z).inner ℝ (hu.hasFDerivAt.fst.sub_const x₀.1)).smul
    hXd.hasFDerivAt.snd
  have hrd := ((hasFDerivAt_const x₀.2 z).inner ℝ hu.hasFDerivAt.snd).smul hXd.hasFDerivAt.snd
  have hd1 (ζ : ℂ) : P (fderiv ℝ V z ζ).1 = (fderiv ℝ X z ζ).1 +
      (s z • (fderiv ℝ X z ζ).2 + ⟪x₀.2, (fderiv ℝ u z ζ).1⟫ • (X z).2) := by
    have h := (P.hasFDerivAt.comp z hV.hasFDerivAt.fst).unique
      ((hXd.hasFDerivAt.fst.add hs).congr_of_eventuallyEq hV1)
    simpa using DFunLike.congr_fun h ζ
  have hd2 (ζ : ℂ) : P (fderiv ℝ V z ζ).2 =
      r z • (fderiv ℝ X z ζ).2 + ⟪x₀.2, (fderiv ℝ u z ζ).2⟫ • (X z).2 := by
    have h := (P.hasFDerivAt.comp z hV.hasFDerivAt.snd).unique (hrd.congr_of_eventuallyEq hV2)
    simpa using DFunLike.congr_fun h ζ
  set M : ℂ → Phase := fun ζ => ((fderiv ℝ X z ζ).1 + s z • (fderiv ℝ X z ζ).2,
    N • (fderiv ℝ X z ζ).2) with hM
  have hrz : r z = N := hr'.self_of_nhds
  have hP (v : Phase) : contactPart (u z) v = (P v.1, P v.2) := by
    rw [KnotContact.contactPart_apply, hl.self_of_nhds, orthogonalPart_smul hN0.ne']
  have hPz : P (u z).2 = 0 := by
    rw [hl.self_of_nhds, map_smul, orthogonalPart_apply, hee, h₀]
    simp
  have hMe (ζ : ℂ) : M ζ = contactPart (u z) (fderiv ℝ V z ζ) -
      (⟪x₀.2, (fderiv ℝ u z ζ).1⟫ • (X z).2, ⟪x₀.2, (fderiv ℝ u z ζ).2⟫ • (X z).2) := by
    rw [hP, hd1, hd2, hrz, hM]
    simp [← add_assoc]
  have hMJ : M 1 + J (u z) (M Complex.I) = 0 := by
    have h2 := congrArg (contactPart (u z)) hE
    have h3 := congrArg (contactPart (u z)) (hJ.fderiv_apply_reebPlane hz (V z) a b)
    have h4 : P (V z).2 = N • (X z).2 := hrz ▸ hV2.self_of_nhds
    have h5 : contactPart (u z) (a • (V z).2, b • (V z).2) =
        (⟪x₀.2, a • (u z).2⟫ • (X z).2, ⟪x₀.2, b • (u z).2⟫ • (X z).2) := by
      have hNr : ⟪x₀.2, (u z).2⟫ = N := hrz
      simp [hP, h4, hNr, smul_smul, real_inner_smul_right]
    have h6 (c d : ℝ) : contactPart (u z) ((b * N⁻¹) • (V z).2 - c • (u z).2,
        -((a * N) • (V z).2) - d • (u z).2) =
          -(⟪x₀.2, -(b * N⁻¹) • (u z).2⟫ • (X z).2, ⟪x₀.2, (a * N) • (u z).2⟫ • (X z).2) := by
      have hNr : ⟪x₀.2, (u z).2⟫ = N := hrz
      simp [hP, h4, hPz, hNr, smul_smul, real_inner_smul_right]
    rw [map_add, map_add, hJ.contactPart_apply hz, map_zero] at h2
    rw [map_add, hJ.contactPart_apply hz, ← hI, ← eq_sub_iff_add_eq, h5, h6] at h3
    rw [hMe, hMe, h1, hI, map_sub, ← h2, h3]
    abel
  have hlp : liouvillePairing (M 1) (M Complex.I) =
      N * liouvillePairing (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) := by
    simp only [hM, liouvillePairing, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (fderiv ℝ X z 1).2 (fderiv ℝ X z Complex.I).2]
    ring
  have hM0 (ζ : ℂ) (h : M ζ = 0) : fderiv ℝ X z ζ = 0 := by
    rw [hM, Prod.mk_eq_zero, smul_eq_zero_iff_right hN0.ne'] at h
    exact Prod.ext (by simpa [h.2] using h.1) h.2
  have hMI : M Complex.I ≠ 0 := fun h' => h (ContinuousLinearMap.ext fun ζ => by
    rw [h', map_zero, add_zero] at hMJ
    have hζ : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by simp [Complex.re_add_im]
    rw [hζ, map_add, map_smul, map_smul, hM0 _ hMJ, hM0 _ h']
    simp)
  have hpos := hJ.liouvillePairing_pos hz hMI
  have h7 (v w : Phase) : liouvillePairing (-w) v = liouvillePairing v w := by
    simp [liouvillePairing]
    ring
  rw [eq_neg_of_add_eq_zero_left hMJ, h7] at hlp
  exact (mul_pos_iff_of_pos_left hN0).1 (hlp ▸ hpos)

/-- The velocity of a moving point in the symplectisation and along the line, as a complex
number. -/
def planeVelocity (x₀ y : Phase) : Phase →L[ℝ] ℂ :=
  (‖y.2‖⁻¹ • (innerSL ℝ x₀.2).comp (ContinuousLinearMap.snd ℝ Space Space)).smulRight (1 : ℂ) +
    ((innerSL ℝ x₀.2).comp (ContinuousLinearMap.fst ℝ Space Space)).smulRight Complex.I

theorem planeVelocity_apply (y v : Phase) : planeVelocity x₀ y v =
    (‖y.2‖⁻¹ * ⟪x₀.2, v.2⟫ : ℝ) + (⟪x₀.2, v.1⟫ : ℝ) * Complex.I := by
  simp [planeVelocity]

theorem planeVelocity_scaleFibre {c : ℝ} (hc : 0 < c) (y v : Phase) :
    planeVelocity x₀ (scaleFibre c y) (scaleFibre c v) = planeVelocity x₀ y v := by
  have h : (c * ‖y.2‖)⁻¹ * (c * ⟪x₀.2, v.2⟫) = ‖y.2‖⁻¹ * ⟪x₀.2, v.2⟫ := by
    rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc.ne', one_mul]
  simp only [planeVelocity_apply, scaleFibre, norm_smul, Real.norm_of_nonneg hc.le,
    real_inner_smul_right, h]

theorem contDiffOn_planeVelocity : ContDiffOn ℝ ∞ (planeVelocity x₀) {y | y.2 ≠ 0} := by
  have h : ContDiffOn ℝ ∞ (fun y : Phase => ‖y.2‖⁻¹) {y | y.2 ≠ 0} :=
    (contDiffOn_snd.norm ℝ fun _ hy => hy).inv fun _ hy => norm_ne_zero_iff.2 hy
  refine contDiffOn_clm_apply.2 fun v => ?_
  simp only [planeVelocity_apply]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.mul contDiffOn_const)).add contDiffOn_const

/-- A vector is known by the two velocities. -/
theorem eq_zero_of_lineVelocity (hy : y.2 ≠ 0) (h1 : lineVelocity x₀ y v = 0)
    (h2 : planeVelocity x₀ y v = 0) : v = 0 := by
  have hn := inv_ne_zero (norm_ne_zero_iff.2 hy)
  rw [lineVelocity_apply, Prod.mk_eq_zero, smul_eq_zero_iff_right hn] at h1
  obtain ⟨h5, h6⟩ := h1
  rw [planeVelocity_apply] at h2
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero, zero_add, Complex.zero_re, Complex.zero_im, mul_eq_zero, hn, false_or] at h3 h4
  rw [h6, smul_zero, sub_zero] at h5
  simp only [orthogonalPart_apply, h3, h4, mul_zero, zero_smul, sub_zero] at h5 h6
  exact Prod.ext h5 h6

/-- The components of `J v` along the line. -/
theorem IsCylindrical.inner_apply_line (hJ : IsCylindrical J) (hy : y.2 ≠ 0)
    (hl : y.2 = ‖y.2‖ • x₀.2) (v : Phase) : ⟪x₀.2, (J y v).1⟫ = ‖y.2‖⁻¹ * ⟪x₀.2, v.2⟫ ∧
      ⟪x₀.2, (J y v).2⟫ = -(‖y.2‖ * ⟪x₀.2, v.1⟫) := by
  have hn := norm_ne_zero_iff.2 hy
  have hp (v : Space) : ⟪y.2, v⟫ = ‖y.2‖ * ⟪x₀.2, v⟫ := by
    conv_lhs => rw [hl, real_inner_smul_left]
  have h1 := inner_fst_apply hJ hy v
  have h2 := inner_snd_apply hJ hy v
  rw [hp, hp, mul_assoc] at h1
  rw [hp, hp, ← mul_neg] at h2
  exact ⟨(mul_left_cancel₀ hn h1).trans (mul_comm _ _), mul_left_cancel₀ hn h2⟩

/-- The velocity in the plane is complex linear. -/
theorem IsCylindrical.planeVelocity_map (hJ : IsCylindrical J) (hy : y.2 ≠ 0)
    (hl : y.2 = ‖y.2‖ • x₀.2) (v : Phase) :
    planeVelocity x₀ y (J y v) = Complex.I * planeVelocity x₀ y v := by
  obtain ⟨h1, h2⟩ := hJ.inner_apply_line hy hl v
  have hn := norm_ne_zero_iff.2 hy
  rw [planeVelocity_apply, planeVelocity_apply, h1, h2, mul_neg, inv_mul_cancel_left₀ hn]
  push_cast
  linear_combination -(⟪x₀.2, v.1⟫ : ℂ) * Complex.I_sq

/-- The velocity in the plane of a vector in the complex frame. -/
theorem IsCylindrical.planeVelocity_complexFrame (hJ : IsCylindrical J) (hy : y.2 ≠ 0)
    (hl : y.2 = ‖y.2‖ • x₀.2) (ζ : Vec) :
    planeVelocity x₀ y (complexFrame J y ζ) = Complex.I * ∑ i, x₀.2 i * ζ i := by
  have h (q : Space) : planeVelocity x₀ y (q, 0) = (∑ i, x₀.2 i * q i : ℝ) * Complex.I := by
    rw [planeVelocity_apply]
    simp [PiLp.inner_apply, mul_comm]
  change planeVelocity x₀ y (horizontalRe ζ + J y (horizontalIm ζ)) = _
  rw [map_add, hJ.planeVelocity_map hy hl]
  have h1 : horizontalRe ζ = (WithLp.toLp 2 fun i => (ζ i).re, 0) := rfl
  have h2 : horizontalIm ζ = (WithLp.toLp 2 fun i => (ζ i).im, 0) := rfl
  rw [h1, h2, h, h, mul_comm, ← mul_add]
  congr 1
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← mul_add, Complex.re_add_im]

/-- **The plane of a disc.**  In the plane over the line a solution of the linearised equation is a
holomorphic function. -/
theorem IsCylindrical.differentiableAt_planeVelocity (hJ : IsCylindrical J) (h₀ : ‖x₀.2‖ = 1)
    (hu : DifferentiableAt ℝ u z) (hz : (u z).2 ≠ 0)
    (hl : ∀ᶠ w in 𝓝 z, (u w).2 = ‖(u w).2‖ • x₀.2)
    (hol : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (hr : fderiv ℝ u z Complex.I ∈ reebPlane (u z)) (hV : DifferentiableAt ℝ V z)
    (hE : fderiv ℝ V z 1 + J (u z) (fderiv ℝ V z Complex.I) +
      fderiv ℝ J (u z) (V z) (fderiv ℝ u z Complex.I) = 0) :
    DifferentiableAt ℂ (fun w => planeVelocity x₀ (u w) (V w)) z := by
  obtain ⟨a, b, hI, h1⟩ := exists_fderiv_of_mem_reebPlane hJ hz hol hr
  set N := ‖(u z).2‖ with hN
  have hN0 : 0 < N := norm_pos_iff.2 hz
  have hee : ⟪x₀.2, x₀.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₀, one_pow]
  have hr' : ∀ᶠ w in 𝓝 z, ‖(u w).2‖ = ⟪x₀.2, (u w).2⟫ := hl.mono fun w hw => by
    conv_rhs => rw [hw, real_inner_smul_right, hee, mul_one]
  have hp (v : Space) : ⟪(u z).2, v⟫ = N * ⟪x₀.2, v⟫ := by
    conv_lhs => rw [hl.self_of_nhds, real_inner_smul_left]
  have hpp : ⟪x₀.2, (u z).2⟫ = N := hr'.self_of_nhds.symm
  have hin (v : Phase →L[ℝ] Space) : HasFDerivAt (fun w => ⟪x₀.2, v (V w)⟫)
      ((innerSL ℝ x₀.2).comp (v.comp (fderiv ℝ V z))) z :=
    (innerSL ℝ x₀.2).hasFDerivAt.comp z (v.hasFDerivAt.comp z hV.hasFDerivAt)
  have hX : (fun w => planeVelocity x₀ (u w) (V w)) =ᶠ[𝓝 z] fun w =>
      ((⟪x₀.2, (u w).2⟫⁻¹ * ⟪x₀.2, (V w).2⟫ : ℝ) : ℂ) + (⟪x₀.2, (V w).1⟫ : ℝ) * Complex.I := by
    filter_upwards [hr'] with w hw
    rw [planeVelocity_apply, hw]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hX
  have hi : HasFDerivAt (fun w => ⟪x₀.2, (u w).2⟫)
      ((innerSL ℝ x₀.2).comp ((ContinuousLinearMap.snd ℝ Space Space).comp (fderiv ℝ u z))) z :=
    (innerSL ℝ x₀.2).hasFDerivAt.comp z hu.hasFDerivAt.snd
  have hn : ⟪x₀.2, (u z).2⟫ ≠ 0 := hpp ▸ hN0.ne'
  have hF := (Complex.ofRealCLM.hasFDerivAt.comp z (((hasDerivAt_inv hn).comp_hasFDerivAt z hi).mul
    (hin (.snd ℝ Space Space)))).add ((Complex.ofRealCLM.hasFDerivAt.comp z
      (hin (.fst ℝ Space Space))).mul_const Complex.I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hF.differentiableAt, ?_⟩
  have e : fderiv ℝ (fun w => ((⟪x₀.2, (u w).2⟫⁻¹ * ⟪x₀.2, (V w).2⟫ : ℝ) : ℂ) +
    (⟪x₀.2, (V w).1⟫ : ℝ) * Complex.I) z = _ := hF.fderiv
  rw [e]
  have h2 := eq_sub_of_add_eq (hJ.fderiv_apply_reebPlane hz (V z) a b)
  rw [← hI] at h2
  rw [h2] at hE
  have hJ1 (v : Phase) : ⟪x₀.2, (J (u z) v).1⟫ = N⁻¹ * ⟪x₀.2, v.2⟫ :=
    (hJ.inner_apply_line hz hl.self_of_nhds v).1
  have hJ2 (v : Phase) : ⟪x₀.2, (J (u z) v).2⟫ = -(N * ⟪x₀.2, v.1⟫) :=
    (hJ.inner_apply_line hz hl.self_of_nhds v).2
  have h3 := congrArg (fun v : Phase => ⟪x₀.2, v.1⟫) hE
  have h4 := congrArg (fun v : Phase => ⟪x₀.2, v.2⟫) hE
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, inner_add_right,
    inner_sub_right, inner_neg_right, hJ1, hJ2, ← hN, real_inner_smul_right, hp, hpp, Prod.fst_zero,
    Prod.snd_zero, inner_zero_right] at h3 h4
  have h5 : ⟪x₀.2, (fderiv ℝ V z 1).1⟫ =
      (b * ⟪x₀.2, (V z).2⟫ - ⟪x₀.2, (fderiv ℝ V z Complex.I).2⟫) * N⁻¹ := by
    field_simp at h3 ⊢
    linarith
  have h6 : ⟪x₀.2, (fderiv ℝ V z 1).2⟫ =
      N * ⟪x₀.2, (fderiv ℝ V z Complex.I).1⟫ + a * N * ⟪x₀.2, (V z).2⟫ := by
    field_simp at h4
    linarith
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN0.ne'
  simp only [hI, h1, h5, h6, hpp, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, map_smul]
  push_cast
  field_simp
  linear_combination ((⟪x₀.2, (fderiv ℝ V z Complex.I).2⟫ : ℂ) - ⟪x₀.2, (V z).2⟫ * b) *
    Complex.I_sq

end KnotContact

end
