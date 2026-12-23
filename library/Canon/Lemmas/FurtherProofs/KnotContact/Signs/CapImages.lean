/-
Images of sections over a cap.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndBounds

/-!
# Images of sections over a cap

Over a cap an admitted section tends exponentially to a multiple of the radial direction, and its
image under the Cauchy-Riemann operator is an admitted right-hand side.  For the radial direction
this is part of the definition of a cap, and the rest decays with all derivatives, while the term of
order zero is bounded in the coordinate of the strip.

## Main results

* `KnotContact.EndOperator.IsCap.dbarOperator_mem`: images of admitted sections are admitted.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {B : ℂ → Vec →L[ℝ] Vec} {v : ℂ → Vec} {w : ℂ}

/-- The operator in the coordinate of the strip. -/
theorem conj_exp_smul_dbarOperator (hv : ContDiffOn ℝ ∞ v upperHalf) (hw : w ∈ endStrip) :
    (starRingEnd ℂ) (Complex.exp w) • dbarOperator (Fin.elim0 : Fin 0 → ℝ) B v (Complex.exp w) =
      fderivWithin ℝ (fun w => v (Complex.exp w)) endStrip w 1 +
        Complex.I • fderivWithin ℝ (fun w => v (Complex.exp w)) endStrip w Complex.I +
      ((starRingEnd ℂ) (Complex.exp w) • B (Complex.exp w)) (v (Complex.exp w)) := by
  have hz : Complex.exp w ∈ upperHalf := by simpa using add_exp_mem hw 0
  have h1 : DifferentiableWithinAt ℝ (fun w => v ((0 : ℝ) + Complex.exp w)) endStrip w := by
    simp only [Complex.ofReal_zero, zero_add]
    exact ((hv _ hz).differentiableWithinAt (by simp)).comp w
      ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars
        ℝ).differentiableAt.differentiableWithinAt
        fun w hw => by simpa using add_exp_mem hw 0
  have h2 (a : ℂ) : fderivWithin ℝ (fun w => v (Complex.exp w)) endStrip w a =
      fderivWithin ℝ v upperHalf (Complex.exp w) (Complex.exp w * a) := by
    simpa using fderivWithin_comp_exp hw h1 a
  rw [dbarOperator, if_pos (puncturedHalf_elim0 ▸ hz), h2, h2]
  set D := fderivWithin ℝ v upperHalf (Complex.exp w)
  have h3 (c : ℂ) : D c = (c.re : ℂ) • D 1 + (c.im : ℂ) • D Complex.I := by
    rw [Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [h3 (_ * 1), h3 (_ * Complex.I)]
  set c := Complex.exp w
  have h4 : (starRingEnd ℂ) c = c.re - c.im * Complex.I := by
    apply Complex.ext <;> simp
  ext k
  simp only [Pi.smul_apply, Pi.add_apply, smul_apply, smul_eq_mul, h4, mul_one, Complex.mul_I_re,
    Complex.mul_I_im, Complex.ofReal_neg]
  linear_combination (-(c.im : ℂ) * D Complex.I k) * Complex.I_sq

/-- Far out the terms of order zero are bounded in the coordinate of the strip. -/
theorem EndOperator.IsStatic.isEndBounded {top : EndOperator} {R : ℝ} (h : top.IsStatic R)
    (hB : B ∈ top.potentials) :
    IsEndBounded 1 fun w => (starRingEnd ℂ) (Complex.exp w) • B (Complex.exp w) := by
  obtain ⟨hBs, R', hR'⟩ := hB
  -- one may take the radius as large as one likes
  obtain ⟨ρ, hρ, hρR'⟩ : ∃ ρ, top.IsStatic ρ ∧ R' ≤ ρ :=
    ⟨max R R', h.mono (le_max_left _ _), le_max_right _ _⟩
  let z (θ : ℝ) : ℂ := ρ * Complex.exp (θ * Complex.I)
  have hz {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : z θ ∈ upperHalf ∧ ‖z θ‖ = ρ := by
    constructor
    · show 0 ≤ (z θ).im
      simp only [z, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hρ.1.le (Real.sin_nonneg_of_mem_Icc hθ)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le]
  have hzs : ContDiff ℝ ∞ z := contDiff_const.mul
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  obtain ⟨N, hN⟩ := isEndBounded_im (σ := 1) (.inl rfl)
    (T := fun θ => (starRingEnd ℂ) (z θ) • B (z θ))
    ((Complex.conjCLE.contDiff.comp hzs).contDiffOn.smul
      (hBs.comp hzs.contDiffOn fun θ hθ => (hz hθ).1))
  refine ⟨max N (Real.log ρ), (hN.mono (stripTail_subset (le_max_left _ _))
    (uniqueDiffOn_stripTail _ _) (uniqueDiffOn_stripTail _ _)).congr fun _ w hw => ?_⟩
  have h1 : ρ ≤ Real.exp w.re := (Real.log_le_iff_le_exp hρ.1).1 (by
    have : max N (Real.log ρ) < 1 * w.re := hw.2
    linarith [le_max_right N (Real.log ρ)])
  obtain ⟨h2, h3⟩ := hz hw.1
  have h4 := hρ.2.2.2 _ h2 h3.ge (Real.exp w.re / ρ) ((one_le_div hρ.1).2 h1)
  have h5 : ((Real.exp w.re / ρ : ℝ) : ℂ) * z w.im = Complex.exp w := by
    have h6 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.1.ne'
    rw [← Complex.re_add_im w, Complex.exp_add]
    simp only [z, Complex.ofReal_div, Complex.ofReal_exp, Complex.re_add_im]
    field_simp
  have h6 : Complex.exp w ∈ upperHalf := by simpa using add_exp_mem hw.1 0
  rw [h5] at h4
  dsimp only
  rw [hR' _ h2 (hρR'.trans h3.ge), hR' _ h6 (hρR'.trans (h1.trans_eq (Complex.norm_exp w).symm)),
    ← h4, ← h5, map_mul, Complex.conj_ofReal, mul_comm, mul_smul]
  rfl

/-- Smooth sections are smooth in the coordinate of the strip. -/
theorem contDiffOn_comp_exp (hv : ContDiffOn ℝ ∞ v upperHalf) :
    ContDiffOn ℝ ∞ (fun w => v (Complex.exp w)) endStrip :=
  hv.comp Complex.contDiff_exp.contDiffOn fun w hw => by simpa using add_exp_mem hw 0

/-- The image of a section that decays at infinity is an admitted right-hand side. -/
theorem dbarOperator_mem_of_isExpDecaying (hBs : ContDiffOn ℝ ∞ B upperHalf)
    (hB : IsEndBounded 1 fun w => (starRingEnd ℂ) (Complex.exp w) • B (Complex.exp w))
    (hv : ContDiffOn ℝ ∞ v upperHalf) (h : IsExpDecaying 1 fun w => v (Complex.exp w)) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B v ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  refine ⟨fun z hz => if_neg hz, contDiffOn_dbarOperator (puncturedHalf_elim0 ▸ hBs)
    (puncturedHalf_elim0 ▸ hv), fun i => i.elim0, ?_⟩
  have hs := contDiffOn_comp_exp hv
  let L : Vec × (ℂ →L[ℝ] Vec) →L[ℝ] Vec :=
    (ContinuousLinearMap.apply ℝ Vec (1 : ℂ) +
      Complex.I • ContinuousLinearMap.apply ℝ Vec Complex.I).comp (.snd ℝ _ _)
  have hA := (isEndBounded_im (σ := 1) (.inl rfl) (T := fun _ => L) contDiffOn_const).add
    (hB.clm_comp ((ContinuousLinearMap.compL ℝ (Vec × (ℂ →L[ℝ] Vec)) Vec Vec).flip (.fst ℝ _ _)))
  refine (hA.clm_apply (.inl rfl) (h.prodMk_fderivWithin (R := 0) (hs.mono fun w hw => hw.1))
    (R := 0) ?_).congr (R := 0) fun w hw _ => ?_
  · exact (hs.prodMk (hs.fderivWithin uniqueDiffOn_endStrip (m := ∞) (by simp))).mono
      fun w hw => hw.1
  · rw [conj_exp_smul_dbarOperator hv hw]
    rfl

/-- **Images of admitted sections** over a cap are admitted right-hand sides. -/
theorem EndOperator.IsCap.dbarOperator_mem {top : EndOperator} {r : Vec} (h : top.IsCap r)
    (hB : B ∈ top.potentials) (hv : v ∈ discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B v ∈ discTargetSpace (Fin.elim0 : Fin 0 → ℝ) := by
  obtain ⟨R, hR⟩ := h.exists_isStatic
  have hBb := hR.isEndBounded hB
  obtain ⟨hBs, R', hR'⟩ := hB
  -- the section with the radial limit
  obtain ⟨⟨-, η, hη, hηt, hηr⟩, -⟩ := h.hasIndex
  obtain ⟨a, ha⟩ := hv.2.2.2.2
  have hvs := hv.2.1
  have hηs : ContDiffOn ℝ ∞ η (puncturedHalf (Fin.elim0 : Fin 0 → ℝ)) := hη.2.1
  have haη : ContDiffOn ℝ ∞ (a • η) (puncturedHalf (Fin.elim0 : Fin 0 → ℝ)) :=
    contDiffOn_const.smul hηs
  have h1 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B η ∈ discTargetSpace (Fin.elim0 : Fin 0 → ℝ) := by
    refine ⟨fun z hz => if_neg hz, contDiffOn_dbarOperator (puncturedHalf_elim0 ▸ hBs) hηs,
      fun i => i.elim0, hηt.2.2.2.congr (R := Real.log (max R' 1)) fun w hw hw' => ?_⟩
    have h3 : R' ≤ ‖Complex.exp w‖ := by
      rw [Complex.norm_exp]
      refine (le_max_left R' 1).trans ((Real.log_le_iff_le_exp (by positivity)).1 ?_)
      linarith
    have h4 : Complex.exp w ∈ upperHalf := by simpa using add_exp_mem hw 0
    show _ = _ • dbarOperator _ _ _ _
    rw [dbarOperator, hR' _ h4 h3]
    rfl
  have h2 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (v - a • η) ∈
      discTargetSpace (Fin.elim0 : Fin 0 → ℝ) := by
    have h3 := contDiffOn_comp_exp (puncturedHalf_elim0 ▸ hvs)
    have h4 := contDiffOn_comp_exp (puncturedHalf_elim0 ▸ hηs)
    refine dbarOperator_mem_of_isExpDecaying hBs hBb (puncturedHalf_elim0 ▸ hvs.sub haη)
      ((ha.add (hηr.const_smul (R := 0) ((h4.sub contDiffOn_const).mono fun w hw => hw.1) (-a))
        (R := 0) (R' := 0) ((h3.sub contDiffOn_const).mono fun w hw => hw.1)
          ((contDiffOn_const.smul (h4.sub contDiffOn_const)).mono fun w hw => hw.1)).congr
            (R := 0) fun w _ _ => ?_)
    show v _ - a • η _ = v _ - a • r + (-a) • (η _ - r)
    module
  have h3 := add_mem h2 (Submodule.smul_mem _ a h1)
  rwa [dbarOperator_sub hvs haη, dbarOperator_smul hηs, sub_add_cancel] at h3

end KnotContact

end
