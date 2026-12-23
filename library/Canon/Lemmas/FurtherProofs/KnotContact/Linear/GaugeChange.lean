/-
Gauges of the linearised equation of a disc in another coordinate of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeSections
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDecay
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.WeightedSpaces
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ShiftedEnds

/-!
# Gauges in other coordinates

A holomorphic map of half planes that carries ends to ends carries the gauge of a linearised
equation with it.  The terms at the ends stay, or they are turned about where the map exchanges the
ends of the strip.

## Main definition

* `KnotContact.flipTerm`: terms of ends in other coordinates.

## Main results

* `KnotContact.IsStripChange.isExpDecaying_comp_sub`: limits at ends in other coordinates.
* `KnotContact.IsSlowEnd.flip`: the index of an end turned about.
* `KnotContact.IsDisc.isGaugedBy_comp`: gauges in other coordinates.
-/

open Set
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

namespace IsStripChange

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ R : ℝ} {b : Bool} {φ : ℂ → ℂ}
  {f : ℂ → F} {G : ℝ → F}

/-- **Limits at the ends** in other coordinates. -/
theorem isExpDecaying_comp_sub (h : IsStripChange σ b φ) (hσ : σ = 1 ∨ σ = -1)
    (hf : IsExpDecaying (flipSign b σ) fun w => f w - G w.im)
    (hfs : ContDiffOn ℝ ∞ f (stripTail (flipSign b σ) R)) (hG : ContDiffOn ℝ ∞ G (Icc 0 Real.pi)) :
    IsExpDecaying σ fun w => f (φ w) - G (flipAngle b w.im) := by
  have hσ' := flipSign_eq b hσ
  have him {g : ℝ → F} (hg : ContDiffOn ℝ ∞ g (Icc 0 Real.pi)) (σ R : ℝ) :
      ContDiffOn ℝ ∞ (fun w : ℂ => g w.im) (stripTail σ R) :=
    (hg.comp Complex.imCLM.contDiff.contDiffOn fun w hw => hw).mono
      (t := stripTail σ R) fun w hw => hw.1
  have hG' : ContDiffOn ℝ ∞ (fun θ => G (flipAngle b θ)) (Icc 0 Real.pi) :=
    hG.comp (contDiff_flipAngle b).contDiffOn (mapsTo_flipAngle b)
  have h1 := h.isExpDecaying_comp hσ hf (hfs.sub (him hG _ _))
  obtain ⟨R₁, hR₁⟩ := (h.isEndBounded_comp hσ
    (hf.isEndBounded hσ' (hfs.sub (him hG _ _)))).exists_contDiffOn
  have h2 := (h.isEndBounded_comp hσ (isEndBounded_im hσ' hG)).add
    ((isEndBounded_im hσ hG').clm_comp (-.id ℝ F))
  simp only [neg_apply, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] at h2
  obtain ⟨R₂, hR₂⟩ := h2.exists_contDiffOn
  have h3 : IsExpDecaying σ fun w => G (φ w).im - G (flipAngle b w.im) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hG.continuousOn_fderivWithin (uniqueDiffOn_Icc Real.pi_pos) (by simp))
    obtain ⟨γ, hγ⟩ := h.limit
    obtain ⟨δ, hδ, D, N, hD⟩ := hγ 0
    obtain ⟨R₃, hR₃⟩ := h.mapsTo
    refine h2.isExpDecaying hσ hδ (M := C * D) (N := max N (R₃ + 1)) fun w hw hwN => ?_
    have h4 := hD w hw ((le_max_left _ _).trans hwN)
    rw [norm_iteratedFDerivWithin_zero] at h4
    have h5 := (convex_Icc 0 Real.pi).norm_image_sub_le_of_norm_fderivWithin_le
      (hG.differentiableOn (by simp)) hC (mapsTo_flipAngle b (x := w.im) hw) (hR₃ (x := w) ⟨hw, by
        show R₃ < _
        linarith [(le_max_right _ _).trans hwN]⟩)
    refine h5.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h4)
      ((norm_nonneg _).trans (hC 0 ⟨le_rfl, Real.pi_pos.le⟩))
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    rw [flipAngle_im]
    simp
  exact (h1.add h3 hR₁ hR₂).congr (R := 0) fun w _ _ => by simp

/-- The derivative of a change of coordinates tends to that of its limit. -/
theorem isExpDecaying_fderivWithin (h : IsStripChange σ b φ) (hσ : σ = 1 ∨ σ = -1) :
    (∃ R, ContDiffOn ℝ ∞ (fun w => fderivWithin ℝ φ endStrip w 1) (stripTail σ R)) ∧
      IsExpDecaying σ fun w => fderivWithin ℝ φ endStrip w 1 - (flipSign b 1 : ℂ) := by
  obtain ⟨γ, hγ⟩ := h.limit
  obtain ⟨R, hR⟩ := h.contDiffOn
  have hn {w : ℂ} (hw : w ∈ stripTail σ R) : stripTail σ R ∈ nhdsWithin w endStrip :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((isOpen_endSide _ _).mem_nhds hw.2))
  have hg := (hR.sub (contDiff_flipStrip b).contDiffOn).sub (contDiffOn_const (c := (γ : ℂ)))
  have hsub : {w ∈ endStrip | R + 1 ≤ σ * w.re} ⊆ stripTail σ R := fun w hw =>
    ⟨hw.1, (lt_add_one R).trans_le hw.2⟩
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ φ endStrip) (stripTail σ R) := fun w hw =>
    (((hR w hw).mono_of_mem_nhdsWithin (hn hw)).fderivWithin_right uniqueDiffOn_endStrip (by simp)
      hw.1).mono inter_subset_left
  refine ⟨⟨R, hd.clm_apply contDiffOn_const⟩, ?_⟩
  have h1 := hγ.prodMk_fderivWithin (hg.mono hsub)
  have h2 := (isEndBounded_const σ ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ →L[ℝ] ℂ)))).clm_apply hσ h1 (R := R) ?_
  · refine h2.congr (R := R) fun w hw hwR => ?_
    have hw' : w ∈ stripTail σ R := ⟨hw, hwR⟩
    have h3 : fderivWithin ℝ (fun w => φ w - flipStrip b w - γ) endStrip w = _ :=
      ((((hR w hw').mono_of_mem_nhdsWithin (hn hw')).differentiableWithinAt
        (by simp)).hasFDerivWithinAt.sub (hasFDerivAt_flipStrip b w).hasFDerivWithinAt |>.sub_const
          (γ : ℂ)).fderivWithin (uniqueDiffOn_endStrip w hw)
    simp [h3]
  · exact hg.prodMk (fun w hw => (((hg w hw).mono_of_mem_nhdsWithin (hn hw)).fderivWithin_right
      uniqueDiffOn_endStrip (by simp) hw.1).mono inter_subset_left)

end IsStripChange

/-- The term of an end in another coordinate. -/
def flipTerm (b : Bool) (A : ℝ → Vec →L[ℝ] Vec) (θ : ℝ) : Vec →L[ℝ] Vec :=
  flipSign b 1 • A (flipAngle b θ)

/-- Slow ends turned about. -/
theorem IsSlowEnd.flip {A : ℝ → Vec →L[ℝ] Vec} {n : ℤ} (h : IsSlowEnd A n) (b : Bool) :
    IsSlowEnd (flipTerm b A) (bif b then 4 - n else n) := by
  cases b
  · rwa [show flipTerm false A = A from funext fun θ => by simp [flipTerm, flipSign, flipAngle]]
  · obtain ⟨δ, hδ, h⟩ := ScaledHalfPlane.exists_shift_reverse (d := 3) (n := n - 1)
      (T' := flipTerm true A) (by simpa [IsSlowEnd] using h) fun θ _ =>
        neg_one_smul ℝ (A (Real.pi - θ))
    refine ⟨δ, hδ, fun s hs => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h s hs
    exact ⟨h1, h2.trans (by push_cast; simp; ring), h3, h4.trans (by push_cast; simp; ring)⟩

section Change

variable {k l : ℕ} {x : Fin k → ℝ} {y : Fin l → ℝ} {T : FramedTarget} {u v : ℂ → Phase}
  {L : Set Phase} {top : ℂ → Phase} {ends : Fin l → ℂ → Phase} {h : ℂ → ℂ}
  {Φ : ℂ → Vec →L[ℂ] Vec}

/-- Terms of order zero in a frame, in another coordinate of the domain. -/
theorem IsHalfPlaneMap.gaugePotential_comp (H : IsHalfPlaneMap x y h)
    (hΦ : ContDiffOn ℝ ∞ Φ (puncturedHalf y)) {B B' : ℂ → Vec →L[ℝ] Vec} {z : ℂ}
    (hz : z ∈ puncturedHalf x) (hB : B' z = (starRingEnd ℂ) (deriv h z) • B (h z)) :
    gaugePotential (fun z => Φ (h z)) B' z =
      (starRingEnd ℂ) (deriv h z) • gaugePotential Φ B (h z) := by
  let A := fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf (h z)
  let a := deriv h z
  have h1 := H.fderivWithin_comp (ξ := fun w => (Φ w).restrictScalars ℝ)
    ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn hΦ) hz
  refine ContinuousLinearMap.ext fun ζ => ?_
  have h2 : (A (a * 1) + I • A (a * I)) ζ = (starRingEnd ℂ) a • (A 1 + I • A I) ζ :=
    DFunLike.congr_fun (apply_add_I_smul A.toLinearMap a) ζ
  rw [gaugePotential, gaugePotential, h1, hB]
  change (Φ (h z)).inverse ((A (a * 1) + I • A (a * I)) ζ +
      (starRingEnd ℂ) a • B (h z) (Φ (h z) ζ)) =
    (starRingEnd ℂ) a • (Φ (h z)).inverse ((A 1 + I • A I) ζ + B (h z) (Φ (h z) ζ))
  rw [h2, ← smul_add]
  exact map_smul (Φ (h z)).inverse _ _

/-- **Gauges** of the linearised equation in another coordinate of the domain. -/
theorem IsDisc.isGaugedBy_comp (hv : IsDisc L T.acs y v top ends) (hT : T.IsComplex)
    (H : IsHalfPlaneMap x y h) (huv : ∀ z ∈ puncturedHalf x, u z = v (h z))
    (hx : Function.Injective x) {r r' : Vec} {A : Option (Fin l) → ℝ → Vec →L[ℝ] Vec}
    (hΦ : (T.problem y v r).IsGaugedBy Φ A) {b : Option (Fin k) → Bool}
    {e' : Option (Fin k) → Option (Fin l)} (He : ∀ e, IsEndMap x y h e (b e) (e' e)) :
    (T.problem x u r').IsGaugedBy (fun z => Φ (h z)) fun e => flipTerm (b e) (A (e' e)) := by
  have hu : ContDiffOn ℝ ∞ u (puncturedHalf x) := (H.contDiffOn_comp hv.contDiffOn).congr huv
  obtain ⟨X, hX⟩ := DiscProblem.exists_isMarkedBy (T.problem y v r)
  have hlim (e : Option (Fin k)) : ∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
      (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
        IsExpDecaying (endSign e) fun w => Φ (h (endPoint x e w)) - G w.im := by
    obtain ⟨G, hG, hGb, hGd⟩ := hΦ.exists_limit (e' e)
    obtain ⟨hs, φ, hφ, R, hR⟩ := He e
    obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint y (e' e)
    have h1 : ContDiffOn ℝ ∞ (fun w => Φ (endPoint y (e' e) w)) (stripTail (endSign (e' e)) R') :=
      hΦ.contDiffOn.comp (contDiff_endPoint _ _).contDiffOn hR'
    refine ⟨fun θ => G (flipAngle (b e) θ), hG.comp (contDiff_flipAngle _).contDiffOn
      (mapsTo_flipAngle _), fun θ hθ => hGb _ (mapsTo_flipAngle _ hθ), ?_⟩
    change IsExpDecaying (endSign (e' e)) _ at hGd
    rw [← hs] at hGd h1
    exact (hφ.isExpDecaying_comp_sub (endSign_eq e) hGd h1 hG).congr (R := R) fun w hw hwR => by
      rw [hR w ⟨hw, hwR⟩]
      rfl
  have hterm (e : Option (Fin k)) : IsExpDecaying (endSign e) fun w => (starRingEnd ℂ)
      (Complex.exp w) • gaugePotential (fun z => Φ (h z)) (T.potential u) (endPoint x e w) -
        flipTerm (b e) (A (e' e)) w.im := by
    obtain ⟨hs, φ, hφ, R, hR⟩ := He e
    have hσ := endSign_eq e
    obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint y (e' e)
    let F (w : ℂ) : Vec →L[ℝ] Vec := (starRingEnd ℂ) (Complex.exp w) •
      gaugePotential Φ (T.potential v) (endPoint y (e' e) w)
    have hF : ContDiffOn ℝ ∞ F (stripTail (endSign (e' e)) R') := contDiff_conj_exp.contDiffOn.smul
      ((hX.sdiff_eq ▸ hΦ.contDiffOn_gaugePotential hX).comp (contDiff_endPoint _ _).contDiffOn hR')
    have hFA : IsExpDecaying (endSign (e' e)) fun w => F w - A (e' e) w.im :=
      hΦ.isExpDecaying_term (e' e)
    have hFb : IsEndBounded (endSign (e' e)) F := hΦ.isEndBounded_gaugePotential hX (e' e)
    rw [← hs] at hF hFA hFb
    have h1 := hφ.isExpDecaying_comp_sub hσ hFA hF (hΦ.contDiffOn_term (e' e))
    have h2 := hφ.isEndBounded_comp hσ hFb
    obtain ⟨R₁, h3⟩ := h2.exists_contDiffOn
    obtain ⟨⟨R₂, h4⟩, h5⟩ := hφ.isExpDecaying_fderivWithin hσ
    obtain ⟨R₃, h6⟩ := hφ.contDiffOn
    obtain ⟨R₄, h7⟩ := H.exists_deriv_mul_exp h6 hR
    obtain ⟨R₅, hR₅⟩ := exists_mapsTo_endPoint x e
    let Q : (Vec →L[ℝ] Vec) →L[ℝ] ℂ →L[ℝ] Vec →L[ℝ] Vec :=
      ((ContinuousLinearMap.lsmul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).flip
    have h8 := h4.sub (contDiffOn_const (c := (flipSign (b e) 1 : ℂ)))
    have hQ : IsEndBounded (endSign e) fun w => Q (F (φ w)) :=
      IsEndBounded.clm_comp (G := ℂ →L[ℝ] Vec →L[ℝ] Vec) h2 Q
    obtain ⟨R₆, h9⟩ := (hQ.bilinear (h5.isEndBounded hσ h8)
      (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] Vec →L[ℝ] Vec))).exists_contDiffOn
    have h10 : ContDiffOn ℝ ∞ (fun w : ℂ => A (e' e) (flipAngle (b e) w.im))
        {w ∈ endStrip | R₁ ≤ endSign e * w.re} :=
      ((hΦ.contDiffOn_term (e' e)).comp (contDiff_flipAngle (b e)).contDiffOn
        (mapsTo_flipAngle _)).comp Complex.imCLM.contDiff.contDiffOn fun w hw => hw.1
    have h11 : ContDiffOn ℝ ∞ (flipSign (b e) 1 • fun w =>
        F (φ w) - A (e' e) (flipAngle (b e) w.im)) {w ∈ endStrip | R₁ ≤ endSign e * w.re} :=
      (h3.sub h10).const_smul (flipSign (b e) 1)
    refine ((hQ.clm_apply hσ h5 h8).add (h1.const_smul (h3.sub h10) _) h9 h11).congr
      (R := max R (max R₄ R₅)) fun w hw hwR => ?_
    have hw₁ : w ∈ stripTail (endSign e) R := ⟨hw, (le_max_left _ _).trans_lt hwR⟩
    have hw₂ := h7 w ⟨hw, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hwR⟩
    have hz := hR₅ ⟨hw, ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hwR⟩
    rw [H.gaugePotential_comp hΦ.contDiffOn hz (hv.potential_comp hT H huv hz), smul_smul,
      ← map_mul, mul_comm, hw₂, hR w hw₁, map_mul, mul_comm, mul_smul]
    refine ContinuousLinearMap.ext fun ζ => ?_
    change (starRingEnd ℂ) _ • F (φ w) ζ - flipSign (b e) 1 • A (e' e) _ ζ =
      (starRingEnd ℂ) _ • F (φ w) ζ + flipSign (b e) 1 • (F (φ w) ζ - A (e' e) _ ζ)
    rw [map_sub, Complex.conj_ofReal, sub_smul, smul_sub, Complex.coe_smul, sub_add_sub_cancel]
  refine ⟨hx, ?_, H.contDiffOn_comp hΦ.contDiffOn, fun z hz => hΦ.bijective _ (H.mapsTo hz),
    fun s hs => ?_, fun e => ?_, fun i => hlim (some i), ?_, fun i => hterm (some i), ?_⟩
  · exact hT.contDiffOn_potential hu fun z hz => by
      rw [huv z hz]
      exact hv.fibre_ne_zero _ (H.mapsTo hz)
  · have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    have h1 := hΦ.range_frame (h s).re fun i hi => H.ne _ hs' i (by
      rw [← H.ofReal_re s]
      exact congrArg _ hi)
    change range (T.boundaryFrame v (h s).re) = _ at h1
    rw [FramedTarget.boundaryFrame, H.ofReal_re s, ← huv _ hs'] at h1
    exact h1
  · exact ((hΦ.contDiffOn_term (e' e)).comp (contDiff_flipAngle (b e)).contDiffOn
      (mapsTo_flipAngle _)).const_smul (flipSign (b e) 1)
  · simpa only [endPoint_none] using! hlim none
  · simpa only [endPoint_none] using! hterm none

end Change

end KnotContact

end
