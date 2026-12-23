/-
Cylinders over nondegenerate chords are regular.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedSections
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CentredEnd

/-!
# Regular cylinders

In the coordinate of the strip about its puncture the linearised equation of a cylinder does not
change under translation.  For a small weight it is an invertible end, so it is onto.

## Main results

* `KnotContact.DiscProblem.IsGaugedBy.bijective_operator`: problems that are one slow end are
  bijective in the spaces with a small weight.
* `KnotContact.DiscProblem.IsGaugedBy.isRegular`: they are regular.
* `KnotContact.LinkDisc.isRegular_of_eq_cylinder`: cylinders are regular.
-/

open MeasureTheory Set
open ScaledHalfPlane (realBoundary scale)
open KnotContact.Compactness (fibreScaling)

noncomputable section

namespace KnotContact

open Gluing (endWeight)

namespace FramedTarget

variable {T : FramedTarget} {κ : ℝ} {u U : ℂ → Phase}

/-- The term of order zero at a translated cylinder is that of the cylinder. -/
theorem potential_of_eq_cylinder (hT : T.IsComplex) (hi : T.IsInvariant) (hU : IsCylinderMap U κ)
    (hUT : ∀ w, fderiv ℝ U w 1 + T.acs (U w) (fderiv ℝ U w Complex.I) = 0) {x a : ℝ} (ha : 0 < a)
    (hu : ∀ w ∈ endStrip, u (x + Complex.exp w) = scaleFibre a (U w)) {w : ℂ} (hw : w ∈ endStrip) :
    (starRingEnd ℂ) (Complex.exp w) • T.potential u (x + Complex.exp w) = T.endTerm U w.im := by
  have hc (w : ℂ) : 0 < a * Real.exp (κ * w.re) := mul_pos ha (Real.exp_pos _)
  have hv (w : ℂ) (hw : w ∈ endStrip) : u (x + Complex.exp w) =
      scaleFibre (a * Real.exp (κ * w.re)) (nearPoint U 1 (w.im, 0)) := by
    rw [hu w hw, hU.eq_scaleFibre w, scaleFibre_scaleFibre, nearPoint_zero]
  have h0 := hU.2.1 (w.im * Complex.I)
  have hd : HasFDerivWithinAt (fun w => u (x + Complex.exp w)) ((fibreScaling
      (a * Real.exp (κ * w.re))).comp (fderiv ℝ U (w.im * Complex.I))) endStrip w := by
    have h := hasFDerivWithinAt_near hU (hasFDerivWithinAt_const (0 : Phase) w endStrip) 1 a
    rw [nearDeriv_zero hU] at h
    exact h.congr hv (hv w hw)
  have hz : (u (x + Complex.exp w)).2 ≠ 0 := by
    rw [hu w hw]
    exact smul_ne_zero ha.ne' (hU.2.1 w)
  have hmem : x + Complex.exp w ∈ upperHalf := by
    simpa [upperHalf] using mapsTo_exp_upperHalf hw
  have hA : (fderivWithin ℝ u upperHalf (x + Complex.exp w)).comp
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) =
        (fibreScaling (a * Real.exp (κ * w.re))).comp (fderiv ℝ U (w.im * Complex.I)) := by
    rw [← hd.fderivWithin (uniqueDiffOn_endStrip w hw)]
    exact ContinuousLinearMap.ext fun v =>
      (fderivWithin_comp_exp hw hd.differentiableWithinAt v).symm
  have hθ : w.im ∈ Icc 0 Real.pi := hw
  rw [potential_eq, hT.termOn_eq (uniqueDiffOn_upperHalf _ hmem)
    (differentiableWithinAt_of_comp_exp hw hd.differentiableWithinAt) hz,
    hT.conj_exp_smul_zeroTerm hz, hA, hv w hw, nearPoint_zero, hi.endVector_scale (hc w) h0,
    hT.zeroTerm_scale (hc w) h0 hi, hT.endTerm_eq hU hθ, endVector, hUT]
  simp

end FramedTarget

namespace DiscProblem.IsGaugedBy

variable {P : DiscProblem} {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec}
  {x : ℝ} {S : ℝ → Vec →L[ℝ] Vec} {n : ℤ}

/-- A gauged problem whose term is that of one slow end on the whole half plane is bijective in the
spaces with a small weight. -/
theorem bijective_operator (h : P.IsGaugedBy Φ T) (hX : P.IsMarkedBy {(x : ℂ)})
    (hS : IsSlowEnd S n) (hT : T none = S) (hP : ∀ z ∈ upperHalf \ {(x : ℂ)},
      gaugePotential Φ P.potential z = ScaledHalfPlane.endTerm S (z - x)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, Function.Bijective (ScaledHalfPlane.operator {(x : ℂ)}
      (endWeight {(x : ℂ)} δ 0) (fun s => (P.frame s).range) P.potential) := by
  obtain ⟨δ₀, hδ₀, hinv⟩ := hS
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  have hw : endWeight {(x : ℂ)} δ 0 = fun z => scale {(x : ℂ)} z ^ (-δ) := by
    funext z
    simp [endWeight]
  rw [hw]
  have hscale := (ScaledHalfPlane.isWeight_scale hX.1).rpow (-δ)
  obtain ⟨C, hC⟩ := h.exists_norm_gaugePotential_le hX
  obtain ⟨M, N, -, -, hMN⟩ := h.exists_equiv hX hscale
  have hb := ScaledHalfPlane.bijective_operator_scale_rpow (hinv δ hδ).1 x
  have hST : ContinuousOn S (Icc 0 Real.pi) := hT ▸ (h.contDiffOn_term none).continuousOn
  rw [← ScaledHalfPlane.operator_eq_of_eqOn hX.1 hscale
    ⟨ScaledHalfPlane.aestronglyMeasurable_of_continuousOn
      (h.contDiffOn_gaugePotential hX).continuousOn, C, hC⟩
    ((ScaledHalfPlane.hasLimits_endTerm hST (by simp)).isTerm hX.1) fun z hz =>
      hP z (by simpa using hz)] at hb
  have h1 : ⇑(ScaledHalfPlane.operator {(x : ℂ)} (fun z => scale {(x : ℂ)} z ^ (-δ))
      (fun s => (P.frame s).range) P.potential) = N ∘ ScaledHalfPlane.operator {(x : ℂ)}
        (fun z => scale {(x : ℂ)} z ^ (-δ)) (realBoundary 3) (gaugePotential Φ P.potential) ∘
          M.symm :=
    funext fun ξ => by simpa using hMN (M.symm ξ)
  rw [h1]
  exact N.bijective.comp (hb.comp M.symm.bijective)

/-- A gauged problem whose term is that of one slow end on the whole half plane is regular. -/
theorem isRegular (h : P.IsGaugedBy Φ T) (hr : P.HasRadial) (hX : P.IsMarkedBy {(x : ℂ)})
    (hS : IsSlowEnd S n) (hT : ∀ e, T e = S) (hP : ∀ z ∈ upperHalf \ {(x : ℂ)},
      gaugePotential Φ P.potential z = ScaledHalfPlane.endTerm S (z - x)) : P.IsRegular := by
  intro f hf
  obtain ⟨δ₁, hδ₁, hsec⟩ := h.exists_mem_sections hr hX (n := fun _ => n) fun e => by rwa [hT]
  obtain ⟨δ₂, hδ₂, hmem⟩ := exists_memLp_scale_smul hX hf
  obtain ⟨δ₃, hδ₃, hbij⟩ := h.bijective_operator hX hS (hT none) hP
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  obtain ⟨hδ1, hδ2, hδ3⟩ : δ < δ₁ ∧ δ < δ₂ ∧ δ < δ₃ := by simpa using hδ
  have hm := hmem δ ⟨hδ0, hδ2⟩ 0 (by simpa)
  obtain ⟨ξ, hξ⟩ := (hbij δ ⟨hδ0, hδ3⟩).2 hm.toLp
  obtain ⟨v, hv, hvf, -⟩ := (hsec δ ⟨hδ0, hδ1⟩).2 f hf ξ (by rw [hξ]; exact hm.coeFn_toLp)
  exact ⟨v, hv, 0, by simp [hvf]⟩

end DiscProblem.IsGaugedBy

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- **The cylinders over nondegenerate chords are regular.** -/
theorem LinkDisc.isRegular_of_eq_cylinder (D : LinkDisc K p J) (h : HasMorseLinkChords K p)
    (i : Fin D.arity) (h1 : D.arity = 1) (hneg : D.isPositive i = false) (hi : D.chord i = D.top)
    {a : ℝ} (ha : 0 < a) (hu : ∀ z ∈ puncturedHalf D.puncture,
      D.toFun z = scaleFibre a (D.top.cylinder false (Complex.log (z - D.puncture i)))) :
    D.IsRegular := by
  have hJ := D.cylindrical
  obtain ⟨V⟩ := nonempty_linkField h.notMem
  obtain ⟨Φ, hΦ, hpot⟩ := D.isDisc.exists_isGaugedBy_linkField (T := linkTarget K p J) rfl hJ
    subset_rfl (fun _ _ => rfl) V
  have hsub (j : Fin D.arity) : j = i := by
    have := i.2
    have := j.2
    exact Fin.ext (by omega)
  have hX : ((linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)).IsMarkedBy
      {(D.puncture i : ℂ)} :=
    ⟨ScaledHalfPlane.isMarking_singleton (by simp), fun a => by
      rw [Finset.mem_singleton, Complex.ofReal_inj]
      exact ⟨fun h => ⟨i, h⟩, fun ⟨j, hj⟩ => hj.trans (congrArg D.puncture (hsub j))⟩⟩
  refine hΦ.isRegular (D.hasIndex h).1 hX (V.exists_endIndex hJ h D.top false) (fun e => ?_)
    fun z hz => ?_
  · cases e with
    | none => rfl
    | some j =>
      change (V.target J).endTerm ((D.chord j).cylinder (D.isPositive j)) = _
      rw [hsub j, hi, hneg]
  · obtain ⟨w, hw, rfl, -⟩ := exists_exp_eq hz.1 hz.2
    have hw1 (w : ℂ) (hw : w ∈ endStrip) :
        D.puncture i + Complex.exp w ∈ puncturedHalf D.puncture :=
      hX.sdiff_eq ▸ ⟨by simpa [upperHalf] using mapsTo_exp_upperHalf hw, by simp⟩
    have h2 := FramedTarget.potential_of_eq_cylinder
      (V.isComplex_target hJ.contDiffOn fun _ => hJ.isTamed) (V.isInvariant_target hJ)
      (D.top.isCylinderMap false) (D.top.fderiv_cylinder hJ false) ha (x := D.puncture i)
      (u := D.toFun) (fun w hw => by
        rw [hu _ (hw1 w hw), add_sub_cancel_left,
          Complex.log_exp (by linarith [hw.1, Real.pi_pos]) hw.2]) hw
    rw [add_sub_cancel_left, ScaledHalfPlane.endTerm, ← Complex.log_im,
      Complex.log_exp (by linarith [hw.1, Real.pi_pos]) hw.2, ← h2,
      inv_smul_smul₀ ((map_ne_zero _).2 (Complex.exp_ne_zero w))]
    exact hpot _ (hw1 w hw)

end KnotContact

end
