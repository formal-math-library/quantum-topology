/-
The velocities of a disc along motions of its domain that are cut off about the punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# Motions cut off about the punctures

The variations at the punctures of a disc may be taken as velocities along translations and
dilations of the domain, with any cutoffs.  The linearised equation sees these where the cutoffs
are not constant.

## Main results

* `KnotContact.FramedTarget.HasEndSpeeds.motionField_mem`: velocities along fields that vanish near
  the ends.
* `KnotContact.FramedTarget.HasEndSpeeds.cut_shift_mem`,
  `KnotContact.FramedTarget.HasEndSpeeds.cut_dilation_mem`: other variations at the punctures.
* `KnotContact.IsDisc.dbarOperator_cut`, `KnotContact.IsDisc.dbarOperator_cut_mem`: their linearised
  equation.
-/

open Set Filter Topology
open scoped ContDiff
open Bornology (cobounded)

noncomputable section

namespace KnotContact

open Gluing (bump endField eventually_bump_eq eventually_bump_eq_zero contDiff_bump)

variable {k : ℕ} {x : Fin k → ℝ} {T : FramedTarget} {u : ℂ → Phase} {r : Vec} {L : Set Phase}
  {top : ℂ → Phase} {ends : Fin k → ℂ → Phase} {κ : Option (Fin k) → ℝ}

namespace FramedTarget.HasEndSpeeds

variable (h : T.HasEndSpeeds x u r κ) (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)

include h hu hT

/-- The velocity along a field that vanishes near the ends is an admitted section. -/
theorem motionField_mem {c : ℂ → ℂ} (hc : ContDiff ℝ ∞ c) (him : ∀ s : ℝ, (c s).im = 0)
    (h1 : ∀ i, c =ᶠ[𝓝 (x i : ℂ)] 0) (h2 : c =ᶠ[cobounded ℂ] 0) :
    T.motionField x u c ∈ (T.problem x u r).sections :=
  field_mem_sections hu hT ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply hc.contDiffOn)
    (fun _ hs => h.fderivWithin_mem hs (him _))
    (fun i => isExpDecaying_field_of_eq_zero ((h1 i).mono fun z hz => by
      rw [hz, Pi.zero_apply, map_zero]))
    (isExpDecaying_field_top_of_eq_zero (h2.mono fun z hz => by rw [hz, Pi.zero_apply, map_zero]))

variable {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {i : Fin k}
  (h1 : ∀ j, ∀ᶠ z in 𝓝 (x j : ℂ), χ z = if i = j then 1 else 0) (h2 : χ =ᶠ[cobounded ℂ] 0)

include hχ h1 h2

/-- The cutoff does not matter. -/
theorem motionField_sub_mem {c : ℂ → ℂ} (hc : ContDiff ℝ ∞ c) (him : ∀ s : ℝ, (c s).im = 0) :
    T.motionField x u (fun z => χ z • c z) -
      T.motionField x u (fun z => bump (x i) (cutoffRadius x) z • c z) ∈
        (T.problem x u r).sections := by
  have hr := cutoffRadius_pos hu.strictMono.injective
  have h3 : T.motionField x u (fun z => χ z • c z) -
      T.motionField x u (fun z => bump (x i) (cutoffRadius x) z • c z) =
        T.motionField x u fun z => (χ z - bump (x i) (cutoffRadius x) z) • c z := by
    rw [motionField, motionField, ← one_smul ℝ (T.field x u fun z => fderivWithin ℝ u upperHalf z
      (bump (x i) (cutoffRadius x) z • c z)), field_sub_smul, motionField]
    simp only [one_smul, ← map_sub, sub_smul]
  rw [h3]
  refine h.motionField_mem hu hT ((hχ.sub (contDiff_bump hr)).smul hc) (fun s => by simp [him])
    (fun j => ?_) ?_
  · filter_upwards [h1 j, eventually_bump_eq hr (four_mul_cutoffRadius_lt hu.strictMono.injective)
      i j] with z h3 h4
    rw [h3, h4, sub_self, zero_smul, Pi.zero_apply]
  · filter_upwards [h2, eventually_bump_eq_zero hr (x i)] with z h3 h4
    rw [h3, h4, Pi.zero_apply, sub_self, zero_smul, Pi.zero_apply]

/-- Up to an admitted section the velocity along a translation that is cut off about a puncture is
the variation that moves it. -/
theorem cut_shift_mem : T.motionField x u (fun z => χ z • (1 : ℂ)) -
    T.endVariation x u (finProdFinEquiv (i, 1)) ∈ (T.problem x u r).sections := by
  have h3 := h.motionField_sub_mem hu hT hχ h1 h2 contDiff_const (c := fun _ => 1) fun _ => rfl
  have h4 : T.endVariation x u (finProdFinEquiv (i, 1)) =
      T.motionField x u fun z => bump (x i) (cutoffRadius x) z • (1 : ℂ) := by
    rw [endVariation_eq, motionField]
    simp only [map_smul, one_ne_zero, if_false]
  rwa [h4]

/-- Up to an admitted section the velocity along a dilation that is cut off about a puncture is a
multiple of the variation that scales the covectors there. -/
theorem cut_dilation_mem : T.motionField x u (fun z => χ z • (z - x i)) -
    κ (some i) • T.endVariation x u (finProdFinEquiv (i, 0)) ∈ (T.problem x u r).sections := by
  have hr := cutoffRadius_pos hu.strictMono.injective
  have h3 := h.motionField_sub_mem hu hT hχ h1 h2 (c := fun z => z - x i) (by fun_prop)
    fun s => by simp
  have h4 := h.dilation_mem hu hT hr (four_mul_cutoffRadius_lt hu.strictMono.injective) i
  have h5 := (discSectionSpace x (T.boundaryFrame u) r).add_mem h3 h4
  have h6 : T.motionField x u (fun z => bump (x i) (cutoffRadius x) z • (z - x i)) =
      T.field x u fun z => fderivWithin ℝ u upperHalf z (endField x (cutoffRadius x) (i, 1) z) :=
    rfl
  rwa [h6, sub_add_sub_cancel] at h5

end FramedTarget.HasEndSpeeds

namespace IsDisc

variable (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)

include hu hT

variable {χ : ℂ → ℝ} {c : ℂ → ℂ}

/-- The linearised equation of the velocity along a holomorphic field that is cut off. -/
theorem dbarOperator_cut {z : ℂ} (hz : z ∈ puncturedHalf x) (hχ : DifferentiableAt ℝ χ z)
    (hc : DifferentiableAt ℂ c z) :
    dbarOperator x (T.potential u) (T.motionField x u fun w => χ w • c w) z =
      ((fderiv ℝ χ z Complex.I - Complex.I * fderiv ℝ χ z 1) * c z) •
        (T.frame (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I) := by
  rw [FramedTarget.motionField, hu.dbarOperator_fderivWithin hT hz (c := fun w => χ w • c w)
    (hχ.hasFDerivAt.smul (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).hasFDerivWithinAt]
  congr 1
  simp
  ring

/-- The velocity along a holomorphic field that is cut off about a puncture has an admitted
right-hand side. -/
theorem dbarOperator_cut_mem (hχ : ContDiff ℝ ∞ χ) {i : Fin k}
    (h1 : ∀ j, ∀ᶠ z in 𝓝 (x j : ℂ), χ z = if i = j then 1 else 0) (h2 : χ =ᶠ[cobounded ℂ] 0)
    (hc : Differentiable ℂ c) :
    dbarOperator x (T.potential u) (T.motionField x u fun w => χ w • c w) ∈ discTargets x := by
  have hcs : ContDiff ℝ ∞ c := (hc.contDiff (n := ∞)).restrict_scalars ℝ
  have h0 {z : ℂ} {a : ℝ} (h : χ =ᶠ[𝓝 z] fun _ => a) (hz : z ∈ puncturedHalf x) :
      dbarOperator x (T.potential u) (T.motionField x u fun w => χ w • c w) z = 0 := by
    rw [hu.dbarOperator_cut hT hz ((hχ.differentiable (by simp)) z) (hc z), h.fderiv_eq]
    simp
  refine mem_discTargets_of_eq_zero (fun z hz => if_neg hz) (contDiffOn_dbarOperator
    (hT.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero)
    (hu.contDiffOn_field_fderivWithin hT (hχ.smul hcs))) (fun j => ?_) ?_
  · exact (h1 j).eventually_nhds.mono fun z hz => h0 hz
  · obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 h2
    refine hasBasis_cobounded_norm.eventually_iff.2 ⟨R + 1, trivial, fun z hz => h0 (a := 0) ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds
      ((lt_add_one R).trans_le hz))] with w hw using hR hw.le

end IsDisc

end KnotContact

end
