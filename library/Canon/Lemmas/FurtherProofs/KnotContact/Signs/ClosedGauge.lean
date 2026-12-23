/-
Changes of frame over the closed disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedTurn

/-!
# Changes of frame over the closed disc

A field of invertible complex linear maps over the closed disc that is the identity on the boundary
carries sections over the closed disc and forms on it to such sections and forms, and the operators
to those with the terms of order zero in the new frame.

## Main definitions

* `KnotContact.IsClosedFrame`: fields of invertible complex linear maps over the closed disc.

## Main results

* `KnotContact.IsClosedFrame.exists_sectionChange`: changes of frame as changes of sections.
-/

open FloerAnalysis.Orientation Set Filter SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A field of invertible complex linear maps over the closed disc, which is `Ψ` in the coordinate
`-1 / z`. -/
structure IsClosedFrame (M Ψ : ℂ → Vec →L[ℂ] Vec) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ M upperHalf
  contDiffOn_turned : ContDiffOn ℝ ∞ Ψ upperHalf
  bijective : ∀ z ∈ upperHalf, Function.Bijective (M z)
  bijective_turned : ∀ z ∈ upperHalf, Function.Bijective (Ψ z)
  eq_turned : ∀ z ∈ upperHalf, z ≠ 0 → Ψ z = M (invert z)

namespace IsClosedFrame

variable {M Ψ M' Ψ' : ℂ → Vec →L[ℂ] Vec} {B : ℂ → Vec →L[ℝ] Vec}

theorem inverse (h : IsClosedFrame M Ψ) :
    IsClosedFrame (fun z => (M z).inverse) fun z => (Ψ z).inverse where
  contDiffOn := contDiffOn_frame_inverse h.contDiffOn h.bijective
  contDiffOn_turned := contDiffOn_frame_inverse h.contDiffOn_turned h.bijective_turned
  bijective z hz := (isInvertible_of_bijective (h.bijective z hz)).inverse.bijective
  bijective_turned z hz := (isInvertible_of_bijective (h.bijective_turned z hz)).inverse.bijective
  eq_turned z hz h0 := by rw [h.eq_turned z hz h0]

theorem comp (h : IsClosedFrame M Ψ) (h' : IsClosedFrame M' Ψ') :
    IsClosedFrame (fun z => (M z).comp (M' z)) fun z => (Ψ z).comp (Ψ' z) where
  contDiffOn := contDiffOn_comp h.contDiffOn h'.contDiffOn
  contDiffOn_turned := contDiffOn_comp h.contDiffOn_turned h'.contDiffOn_turned
  bijective z hz := (h.bijective z hz).comp (h'.bijective z hz)
  bijective_turned z hz := (h.bijective_turned z hz).comp (h'.bijective_turned z hz)
  eq_turned z hz h0 := by rw [h.eq_turned z hz h0, h'.eq_turned z hz h0]

/-- A term of order zero over the closed disc in another frame. -/
theorem gaugePotential_mem (h : IsClosedFrame M Ψ) (hB : B ∈ closedPotentials) :
    gaugePotential M B ∈ closedPotentials := by
  obtain ⟨hs, b, hb, hbB⟩ := hB
  exact ⟨contDiffOn_gauged h.contDiffOn h.bijective hs, gaugePotential Ψ b,
    contDiffOn_gauged h.contDiffOn_turned h.bijective_turned hb,
    fun z hz h0 => gaugePotential_invert h.contDiffOn h.eq_turned hbB hz h0⟩

/-- Forms over the closed disc in another frame. -/
theorem mul_mem_closedTargets (h : IsClosedFrame M Ψ) {f : ℂ → Vec} (hf : f ∈ closedTargets) :
    frameMul M f ∈ closedTargets := by
  obtain ⟨h0, hs, g, hg, hgf⟩ := hf
  have key {M : ℂ → Vec →L[ℂ] Vec} {f : ℂ → Vec} (hM : ContDiffOn ℝ ∞ M upperHalf)
      (hf : ContDiffOn ℝ ∞ f upperHalf) : ContDiffOn ℝ ∞ (fun z => M z (f z)) upperHalf :=
    ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn hM).clm_apply hf
  refine ⟨fun z hz => by rw [frameMul_apply, h0 z hz, map_zero], key h.contDiffOn hs, _,
    key h.contDiffOn_turned hg, fun z hz hz0 => ?_⟩
  rw [hgf z hz hz0, h.eq_turned z hz hz0, invertForm, invertForm, frameMul_apply, map_smul]

/-- A change of frame that is the identity on the real line is so at infinity. -/
theorem turned_eq_id (h : IsClosedFrame M Ψ) (hr : ∀ s : ℝ, M s = .id ℂ Vec) (s : ℝ) :
    Ψ s = .id ℂ Vec := by
  have hs (s : ℝ) : (s : ℂ) ∈ upperHalf := le_of_eq (Complex.ofReal_im s).symm
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (f := fun s : ℝ => Ψ s)
    (h.contDiffOn_turned.continuousOn.comp_continuous Complex.continuous_ofReal hs)
    continuous_const fun s hs0 => ?_) s
  exact (h.eq_turned s (hs s) (Complex.ofReal_ne_zero.2 hs0)).trans
    ((congrArg M (invert_ofReal s)).trans (hr _))

/-- Sections over the closed disc in another frame. -/
theorem mul_mem_closedSections (h : IsClosedFrame M Ψ) (hr : ∀ s : ℝ, M s = .id ℂ Vec)
    {ξ : ℂ → Vec} (hξ : ξ ∈ closedSections) : frameMul M ξ ∈ closedSections := by
  obtain ⟨h0, hs, hξr, g, hg, hgr, hgξ⟩ := hξ
  have key {M : ℂ → Vec →L[ℂ] Vec} {f : ℂ → Vec} (hM : ContDiffOn ℝ ∞ M upperHalf)
      (hf : ContDiffOn ℝ ∞ f upperHalf) : ContDiffOn ℝ ∞ (fun z => M z (f z)) upperHalf :=
    ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn hM).clm_apply hf
  refine ⟨fun z hz => by rw [frameMul_apply, h0 z hz, map_zero], key h.contDiffOn hs,
    fun s i => ?_, _, key h.contDiffOn_turned hg, fun i => ?_, fun z hz hz0 => ?_⟩
  · rw [frameMul_apply, hr]
    exact hξr s i
  · have h1 := h.turned_eq_id hr 0
    rw [Complex.ofReal_zero] at h1
    rw [h1]
    exact hgr i
  · rw [hgξ z hz hz0, h.eq_turned z hz hz0, frameMul_apply]

/-- **Changes of frame as changes of sections.** -/
theorem exists_sectionChange (h : IsClosedFrame M Ψ) (hr : ∀ s : ℝ, M s = .id ℂ Vec) :
    ∃ C : SectionChange closedSectionSpace closedTargetSpace (discForms (Fin.elim0 : Fin 0 → ℝ))
        closedSectionSpace closedTargetSpace (discForms (Fin.elim0 : Fin 0 → ℝ)),
      C.out = frameMul (fun z => (M z).inverse) ∧ C.back = frameMul M ∧ ∀ B ∈ closedPotentials,
        C.Intertwines (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B)
          (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential M B)) := by
  have hr' (s : ℝ) : (M s).inverse = .id ℂ Vec := by rw [hr, ContinuousLinearMap.inverse_id]
  refine ⟨⟨frameMul fun z => (M z).inverse, frameMul M, ?_, ?_,
    fun q hq => gauge_mem_discForms M hq, fun q hq => ⟨_, gauge_mem_discForms _ hq,
      fun u hu => congrArg q (frameMul_inverse_frameMul h.bijective hu.1).symm⟩⟩, rfl, rfl,
    fun B hB => ⟨(realises_closed hB).isLinearMap, fun u hu => dbarOperator_mem_closedTargets hB hu,
      fun u hu => dbarOperator_gaugePotential h.contDiffOn h.bijective B hu.2.1⟩⟩
  · exact InvOn.bijOn ⟨fun f hf => frameMul_frameMul_inverse h.bijective hf.1,
      fun f hf => frameMul_inverse_frameMul h.bijective hf.1⟩
      (fun f hf => h.inverse.mul_mem_closedTargets hf) fun f hf => h.mul_mem_closedTargets hf
  · exact InvOn.bijOn ⟨fun f hf => frameMul_inverse_frameMul h.bijective hf.1,
      fun f hf => frameMul_frameMul_inverse h.bijective hf.1⟩
      (fun f hf => h.mul_mem_closedSections hr hf)
      fun f hf => h.inverse.mul_mem_closedSections hr' hf

end IsClosedFrame

end KnotContact

end
