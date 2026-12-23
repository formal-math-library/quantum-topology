/-
The points of a covering of a curve where its map to the sphere is vertical.
-/
import Canon.Lemmas.Quaternion.FreeAction
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveIndependence

/-!
# Vertical points of the map to the sphere

On the covering of the curve of genus two the direction of the null vector of the roots is a
holomorphic map to the sphere.  It takes the values `k` and `-k` at the four points over the branch
point where the third root vanishes.  This zero is simple, so the derivative of the map does not
vanish there.  At two of the four points the direction and the imaginary part of the first function
of the roots have different signs.

## Main definition

* `FurtherProofs.PropertyP.IsVertical`: these two points.

## Main results

* `FurtherProofs.PropertyP.exists_isVertical_iff`: there are two of them.
* `FurtherProofs.PropertyP.mfderiv_coverNormal_ne_zero`: the derivative of the map.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {p : curveRoots.Cover} {v : Fin 4 → ℂ}

/-- The direction of a null vector in terms of its parts. -/
theorem nullMap_eq (v : Fin 3 → ℂ) : nullMap v =
    -((Quaternion.normSq (vectorRe v))⁻¹ • (vectorIm v * vectorRe v)) := by
  have h : star (vectorRe v) = -vectorRe v := Quaternion.star_eq_neg.2 (re_vectorRe v)
  rw [nullMap, Quaternion.instInv]
  show vectorIm v * ((Quaternion.normSq (vectorRe v))⁻¹ • star (vectorRe v)) = _
  rw [h, mul_smul_comm, mul_neg, smul_neg]

/-- The component `j` of the map to the sphere. -/
theorem imJ_coverNormal (p : curveRoots.Cover) :
    (coverNormal p).imJ = -2 * (curveRoots.root 0 p).re := by
  obtain ⟨v, hv⟩ := IsCoverLift.exists_eq p
  have h1 := hv.1.sum_sq
  have h2 := congrArg Complex.re h1
  simp [Fin.sum_univ_three, sq, Fin.init] at h2
  have h3 : liftSize v = 2 * Quaternion.normSq (vectorRe (Fin.init v)) := by
    simp [liftSize, Quaternion.normSq_def', Fin.init, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    linarith
  have h4 : Quaternion.normSq (vectorRe (Fin.init v)) ≠ 0 := by
    rw [Ne, Quaternion.normSq_eq_zero]
    exact vectorRe_ne_zero hv.1.sum_sq hv.1.init_ne_zero
  rw [hv.coverNormal_eq, ← hv.2 0, liftNormal, nullMap_eq]
  simp only [liftFun, h3, Matrix.cons_val_zero]
  field_simp
  simp [Fin.init]
  rw [mul_inv_cancel_left₀ h4]
  ring

/-- Where the map to the sphere is vertical, the third root is zero. -/
theorem IsCoverLift.apply_two_eq_zero_iff (h : IsCoverLift p v) :
    v 2 = 0 ↔ (coverNormal p).imI = 0 ∧ (coverNormal p).imJ = 0 := by
  have hN := coverNormal_mul_self p
  have h0 := Quaternion.re_eq_zero_of_mul_self hN
  have h1 : coverNormal p * vectorRe (Fin.init v) = vectorIm (Fin.init v) := by
    rw [h.coverNormal_eq]
    exact nullMap_mul_vectorRe h.1.sum_sq h.1.init_ne_zero
  constructor
  · intro h2
    rw [h.coverNormal_eq, liftNormal, nullMap_eq]
    simp [Fin.init, h2]
  · rintro ⟨h2, h3⟩
    have h4 := congrArg QuaternionAlgebra.re h1
    have h5 := congrArg QuaternionAlgebra.imK h1
    simp [h0, h2, h3, Fin.init] at h4 h5
    refine Complex.ext (h4.resolve_left fun h6 => ?_) h5.symm
    have h7 := congrArg QuaternionAlgebra.re hN
    simp [h0, h2, h3, h6] at h7

/-- The affine coordinates in terms of the roots. -/
theorem IsCurveLift.coords_eq {r : Curve 2} (h : IsCurveLift r v) (hr : r ∈ piece false) {q : ℂ}
    (hq : q = (5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2) :
    coords false r = (-12 / 13 - v 2 * (v 2 / (26 * q)), v 2 * (v 0 * v 1 * v 3 / q ^ 3)) := by
  obtain ⟨p, q', hpq, hv, hr'⟩ := h
  obtain ⟨hf, -, hc, -⟩ := coords_of_eq_enc hpq hr'
  have h1 : q = q' := by
    rw [hq, hv, hv]
    simp [curveFactor]
    ring
  subst h1
  have h2 : v 2 ^ 2 = -(26 * p + 24 * q) := hv 2
  have h3 := hf.1 hr
  rw [hc h3, Fin.prod_univ_four]
  refine Prod.ext ?_ ?_
  · field_simp
    linear_combination 13 * h2
  · field_simp

/-- The zeros of the third root are finite. -/
theorem IsCurveLift.mem_piece {r : Curve 2} (h : IsCurveLift r v) (h0 : v 2 = 0) :
    r ∈ piece false := by
  obtain ⟨p, q, hpq, hv, hr⟩ := h
  refine (coords_of_eq_enc hpq hr).1.2 fun hq => ?_
  have h2 : v 2 ^ 2 = -(26 * p + 24 * q) := hv 2
  rw [h0, hq] at h2
  simp [hq] at h2 hpq
  exact hpq h2

/-- **The third root has simple zeros.** -/
theorem deriv_root_ne_zero {φ : OpenPartialHomeomorph (Curve 2) ℂ} (hφ : IsCompatibleChart φ)
    {z : ℂ} (hz : z ∈ φ.target) {F : ℂ → Fin 4 → ℂ} {F' : Fin 4 → ℂ} (hF : HasDerivAt F F' z)
    (hc : ∀ᶠ w in 𝓝 z, IsCurveLift (φ.symm w) (F w)) (h0 : F z 2 = 0) : F' 2 ≠ 0 := by
  intro h1
  have hr : φ.symm z ∈ piece false := hc.self_of_nhds.mem_piece h0
  have hFm : ∀ m, HasDerivAt (fun w => F w m) (F' m) z := hasDerivAt_pi.1 hF
  set Q : ℂ → ℂ := fun w => (5 * F w 0 ^ 2 / 21 - F w 1 ^ 2) / 2
  have hQ : Q z ≠ 0 := (hc.self_of_nhds.exists_ne_zero hr).1
  have hQd : DifferentiableAt ℂ Q z := (((((hFm 0).differentiableAt.pow 2).const_mul 5).div_const
    21).sub ((hFm 1).differentiableAt.pow 2)).div_const 2
  have h2 : ∀ {G : ℂ → ℂ}, DifferentiableAt ℂ G z → HasDerivAt (fun w => F w 2 * G w) 0 z :=
    fun hG => by simpa [h0, h1] using (hFm 2).fun_mul hG.hasDerivAt
  have h3 := ((h2 ((hFm 2).differentiableAt.div (hQd.const_mul 26)
    (mul_ne_zero (by norm_num) hQ))).const_sub (-12 / 13)).prodMk
      (h2 ((((hFm 0).differentiableAt.mul (hFm 1).differentiableAt).mul
        (hFm 3).differentiableAt).div (hQd.pow 3) (pow_ne_zero 3 hQ)))
  refine deriv_coords_ne_zero hφ hz hr (HasDerivAt.deriv ?_)
  rw [neg_zero] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hc, (φ.continuousAt_symm hz).eventually ((isOpen_piece false).mem_nhds hr)]
    with w h4 h5
  exact h4.coords_eq h5 rfl

/-- The roots are perpendicular to the map to the sphere. -/
theorem IsCoverLift.sum_mul_eq_zero (h : IsCoverLift p v) :
    ∑ l : Fin 3, (quaternionPart l (coverNormal p) : ℂ) * v l.castSucc = 0 := by
  have hN := coverNormal_mul_self p
  have h0 := Quaternion.re_eq_zero_of_mul_self hN
  have h1 : coverNormal p * vectorRe (Fin.init v) = vectorIm (Fin.init v) := by
    rw [h.coverNormal_eq]
    exact nullMap_mul_vectorRe h.1.sum_sq h.1.init_ne_zero
  have h2 : coverNormal p * vectorIm (Fin.init v) = -vectorRe (Fin.init v) := by
    rw [← h1, ← mul_assoc, hN, neg_one_mul]
  have h3 := congrArg QuaternionAlgebra.re h1
  have h4 := congrArg QuaternionAlgebra.re h2
  simp [h0, Fin.init] at h3 h4
  simp only [quaternionPart_apply, Fin.sum_univ_three]
  refine Complex.ext ?_ ?_
  · simp
    linarith
  · simp
    linarith

/-- Where the map to the sphere is vertical, its derivative is not zero. -/
theorem mfderiv_coverNormal_ne_zero (h1 : (coverNormal p).imI = 0) (h2 : (coverNormal p).imJ = 0) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) coverNormal p ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hp⟩ := exists_isCoverLift p
  obtain ⟨ψ, hψ, hψe⟩ := exists_section_proj p
  set r := curveRoots.proj p
  set φ := chartAt ℂ r
  have hr : r ∈ φ.source := mem_chart_source ℂ r
  have hφr : φ.symm (φ r) = r := φ.left_inv hr
  have hφd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ r) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ r) (φ.map_source hr)
  have hF : DifferentiableAt ℂ (fun w => v (φ.symm w)) (φ r) :=
    mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp (φ r) (hφr.symm ▸ hv.mdifferentiableAt (by simp)) hφd)
  have hψd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ (φ.symm (φ r)) := hφr.symm ▸ hψe.self_of_nhds.1
  set c : ℂ → curveRoots.Cover := ψ ∘ φ.symm
  have hc0 : c (φ r) = p := (congrArg ψ hφr).trans hψ
  have hcd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (φ r) := MDifferentiableAt.comp (φ r) hψd hφd
  have hcr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (φ r)
      ((mfderiv 𝓘(ℂ) 𝓘(ℂ) c (φ r) : ℂ →L[ℂ] ℂ).restrictScalars ℝ) :=
    ⟨hcd.hasMFDerivAt.1, hcd.hasMFDerivAt.2.restrictScalars ℝ⟩
  have hN1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) coverNormal (c (φ r)) 0 := by
    rw [hc0, ← h0]
    exact ((contMDiff_coverNormal p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hN2 : HasFDerivAt (coverNormal ∘ c) (0 : ℂ →L[ℝ] ℍ[ℝ]) (φ r) :=
    (hasMFDerivAt_iff_hasFDerivAt.1 (hN1.comp (φ r) hcr)).congr_fderiv
      (ContinuousLinearMap.zero_comp _)
  have he : ∀ᶠ w in 𝓝 (φ r), IsCoverLift (c w) (v (φ.symm w)) ∧
      curveRoots.proj (c w) = φ.symm w := by
    have h3 := hcd.continuousAt
    rw [ContinuousAt, hc0] at h3
    have h4 := hφd.continuousAt
    rw [ContinuousAt, hφr] at h4
    filter_upwards [h3.eventually hp, h4.eventually hψe] with w h6 h7
    have h8 : curveRoots.proj (c w) = φ.symm w := h7.2
    rw [h8] at h6
    exact ⟨h6, h8⟩
  -- the derivative of the equation between the roots and the map
  have h3 : ∀ l, HasDerivAt (fun w => (quaternionPart l (coverNormal (c w)) : ℂ)) 0 (φ r) :=
    fun l => by
      have h4 := (Complex.ofRealCLM.comp (quaternionPart l)).hasFDerivAt.comp (φ r) hN2
      rw [ContinuousLinearMap.comp_zero] at h4
      have h5 := hasFDerivAt_of_restrictScalars (𝕜' := ℂ) (f' := 0) ℝ h4 rfl
      exact h5.hasDerivAt
  have h4 := hasDerivAt_pi.1 hF.hasDerivAt
  set F' := deriv (fun w => v (φ.symm w)) (φ r)
  have h5 := HasDerivAt.fun_sum (u := Finset.univ) fun (l : Fin 3) _ =>
    (h3 l).fun_mul (h4 l.castSucc)
  have h6 := h5.unique ((hasDerivAt_const (φ r) (0 : ℂ)).congr_of_eventuallyEq
    (he.mono fun w hw => hw.1.sum_mul_eq_zero))
  simp only [quaternionPart_apply, hc0, Fin.sum_univ_three] at h6
  simp [h1, h2] at h6
  have h7 := he.self_of_nhds.1
  rw [hc0] at h7
  refine h6.elim (fun h8 => ?_) (deriv_root_ne_zero (chart_mem_atlas ℂ r) (φ.map_source hr)
    hF.hasDerivAt (he.mono fun w hw => hw.2 ▸ hw.1.1) (h7.apply_two_eq_zero_iff.2 ⟨h1, h2⟩))
  have h9 := congrArg QuaternionAlgebra.re (coverNormal_mul_self p)
  simp [Quaternion.re_eq_zero_of_mul_self (coverNormal_mul_self p), h1, h2, h8] at h9

/-- The map to the sphere is vertical at the point `p` of the covering, and the imaginary part of
the first root has the other sign. -/
def IsVertical (p : curveRoots.Cover) : Prop :=
  (coverNormal p).imI = 0 ∧ (coverNormal p).imJ = 0 ∧
    (coverNormal p).imK * (curveRoots.root 0 p).im < 0

/-- The first root is imaginary. -/
theorem IsVertical.re_root (h : IsVertical p) : (curveRoots.root 0 p).re = 0 := by
  have h1 := imJ_coverNormal p
  rw [h.2.1] at h1
  linarith

/-- The map to the sphere is `k` or `-k`. -/
theorem IsVertical.imK_mul_self (h : IsVertical p) :
    (coverNormal p).imK * (coverNormal p).imK = 1 := by
  have h1 := congrArg QuaternionAlgebra.re (coverNormal_mul_self p)
  simp [Quaternion.re_eq_zero_of_mul_self (coverNormal_mul_self p), h.1, h.2.1] at h1
  exact h1

/-- The product of the two signs. -/
theorem IsVertical.imK_mul_im (h : IsVertical p) :
    (coverNormal p).imK * (curveRoots.root 0 p).im = -‖curveRoots.root 0 p‖ := by
  have h1 := Complex.sq_norm (curveRoots.root 0 p)
  rw [Complex.normSq_apply, h.re_root] at h1
  have h2 : ((coverNormal p).imK * (curveRoots.root 0 p).im - ‖curveRoots.root 0 p‖) *
      ((coverNormal p).imK * (curveRoots.root 0 p).im + ‖curveRoots.root 0 p‖) = 0 := by
    linear_combination (curveRoots.root 0 p).im ^ 2 * h.imK_mul_self - h1
  refine eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h2).resolve_left ?_)
  linarith [norm_nonneg (curveRoots.root 0 p), h.2.2]

/-- The group changes the signs. -/
theorem isVertical_smul_iff (g : Fin 2 → ℤˣ) (hp : (coverNormal p).imI = 0)
    (hp' : (coverNormal p).imJ = 0) : IsVertical (g • p) ↔
      (g 1 : ℤ) * ((coverNormal p).imK * (curveRoots.root 0 p).im) < 0 := by
  have h1 := fun l => quaternionPart_pairTwist g l (coverNormal p)
  simp only [← coverNormal_smul, quaternionPart_apply] at h1
  have h2 : (coverNormal (g • p)).imI = (g 1 : ℤ) * (coverNormal p).imI := h1 0
  have h3 : (coverNormal (g • p)).imJ = (g 0 : ℤ) * (coverNormal p).imJ := h1 1
  have h4 : (coverNormal (g • p)).imK = ((g 0 * g 1 : ℤˣ) : ℤ) * (coverNormal p).imK := h1 2
  rw [IsVertical, h2, h3, h4, hp, hp', RootData.root_smul]
  rcases Int.units_eq_one_or (g 0) with h5 | h5 <;>
    rcases Int.units_eq_one_or (g 1) with h6 | h6 <;> simp [h5, h6]

/-- **There are two vertical points** with this sign. -/
theorem exists_isVertical_iff : ∃ p₀ : curveRoots.Cover, ∀ p, IsVertical p ↔
    p = p₀ ∨ p = (![-1, 1] : Fin 2 → ℤˣ) • p₀ := by
  obtain ⟨r, -, hr, hrc⟩ := exists_point (g := 2) (k := false) (c := (-12 / 13, 0)) (by
    rw [zero_pow two_ne_zero]
    refine ((prod_curveFactor _ 1).symm.trans (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)).symm
    show -(26 * (-12 / 13 : ℂ) + 24 * 1) = 0
    norm_num)
  -- the points of the covering over this point
  have h1 : ∀ p, curveRoots.proj p = r ↔ (coverNormal p).imI = 0 ∧ (coverNormal p).imJ = 0 :=
    fun p => by
      obtain ⟨v, hv⟩ := IsCoverLift.exists_eq p
      rw [← hv.apply_two_eq_zero_iff]
      constructor
      · rintro rfl
        have h2 := hv.1.coords_eq hr rfl
        have h3 := (hv.1.exists_ne_zero hr).1
        rw [hrc] at h2
        have h4 := sub_eq_self.1 (congrArg Prod.fst h2).symm
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact h5
        · exact (div_eq_zero_iff.1 h5).resolve_right (mul_ne_zero (by norm_num) h3)
      · intro h0
        have h2 := hv.1.mem_piece h0
        refine eq_of_coords_eq hr h2 ?_
        rw [hv.1.coords_eq h2 rfl, hrc, h0]
        simp
  obtain ⟨p₁, hp₁⟩ := surjective_proj_curveRoots r
  obtain ⟨h2, h3⟩ := (h1 p₁).1 hp₁
  have h4 : (coverNormal p₁).imK * (curveRoots.root 0 p₁).im ≠ 0 := by
    have h5 := imJ_coverNormal p₁
    rw [h3] at h5
    refine mul_ne_zero (fun h6 => ?_) fun h6 => RootData.root_ne_zero 0 p₁
      (Complex.ext (by simpa using h5) h6)
    have h7 := congrArg QuaternionAlgebra.re (coverNormal_mul_self p₁)
    simp [Quaternion.re_eq_zero_of_mul_self (coverNormal_mul_self p₁), h2, h3, h6] at h7
  obtain ⟨p₀, hp₀⟩ : ∃ p, IsVertical p := by
    rcases lt_or_gt_of_ne h4 with h5 | h5
    · exact ⟨p₁, h2, h3, h5⟩
    · refine ⟨(![1, -1] : Fin 2 → ℤˣ) • p₁, (isVertical_smul_iff _ h2 h3).2 ?_⟩
      simpa using h5
  refine ⟨p₀, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := RootData.proj_eq_iff.1
      (((h1 p₀).2 ⟨hp₀.1, hp₀.2.1⟩).trans ((h1 p).2 ⟨hp.1, hp.2.1⟩).symm)
    have h5 := (isVertical_smul_iff g hp₀.1 hp₀.2.1).1 hp
    have h6 : g 1 = 1 := (Int.units_eq_one_or (g 1)).resolve_right fun h6 => by
      rw [h6] at h5
      simp at h5
      exact h5.not_gt hp₀.2.2
    rcases Int.units_eq_one_or (g 0) with h7 | h7
    · left
      have h8 : g = 1 := funext fun i => by fin_cases i <;> simp [h6, h7]
      rw [h8, one_smul]
    · right
      have h8 : g = ![-1, 1] := funext fun i => by fin_cases i <;> simp [h6, h7]
      rw [h8]
  · rintro (rfl | rfl)
    · exact hp₀
    · rw [isVertical_smul_iff _ hp₀.1 hp₀.2.1]
      simpa using hp₀.2.2

end FurtherProofs.PropertyP
