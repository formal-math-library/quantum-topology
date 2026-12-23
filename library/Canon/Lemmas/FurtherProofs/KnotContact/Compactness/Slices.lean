/-
Slices of curves on necks of the strip.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfCircles
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Isoperimetric
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StripCurves

/-!
# Slices of the strip

In the coordinate of the strip the half circles about a real point are the slices on which the real
part is constant.  The energy density bounds the contact part of their velocity.

## Main results

* `KnotContact.Compactness.IsBoundedCurve.halfAction_eq`: the action of a slice.
* `KnotContact.Compactness.IsBoundedCurve.integral_contactPart_le`: the contact part of the
  velocity.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {T : Target} {u U : ℂ → Phase} {x t t' a : ℝ}

section

variable (hU : IsBoundedCurve T L R endStrip {w | 0 < neckDepth t t' w} U) (ha : t < a)
  (ha' : a < t')
include ha ha'

theorem slice_mem {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) :
    (a + φ * Complex.I : ℂ) ∈ {w | 0 < neckDepth t t' w} ∩ endStrip :=
  ⟨neckDepth_pos_iff.2 (by simpa using ⟨ha, ha'⟩), by simpa [endStrip] using hφ⟩

include hU

theorem IsBoundedCurve.contDiffOn_slice :
    ContDiffOn ℝ ∞ (fun φ : ℝ => U (a + φ * Complex.I)) (Icc 0 Real.pi) :=
  hU.contDiffOn.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn
    fun _ hφ => slice_mem ha ha' hφ

theorem IsBoundedCurve.continuousOn_velocity : ContinuousOn
    (fun φ : ℝ => fderivWithin ℝ U endStrip (a + φ * Complex.I) Complex.I) (Icc 0 Real.pi) :=
  ((continuousOn_fderivWithin hU.contDiffOn hU.isOpen uniqueDiffOn_endStrip).comp (by fun_prop)
    fun _ hφ => slice_mem ha ha' hφ).clm_apply continuousOn_const

/-- The velocity of a slice. -/
theorem IsBoundedCurve.hasDerivAt_slice {φ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun φ : ℝ => U (a + φ * Complex.I))
      (fderivWithin ℝ U endStrip (a + φ * Complex.I) Complex.I) φ := by
  have h1 : endStrip ∈ 𝓝 (a + φ * Complex.I : ℂ) := by
    refine mem_of_superset ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds ?_)
      fun w hw => ⟨hw.1.le, hw.2.le⟩
    simpa using hφ
  have h2 : HasFDerivAt U (fderivWithin ℝ U endStrip (a + φ * Complex.I)) (a + φ * Complex.I) := by
    rw [fderivWithin_of_mem_nhds h1]
    exact ((hU.contDiffOn.contDiffAt (inter_mem (hU.isOpen.mem_nhds
      (slice_mem ha ha' (Ioo_subset_Icc_self hφ)).1) h1)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasDerivAt (fun φ : ℝ => (a + φ * Complex.I : ℂ)) Complex.I φ := by
    simpa using ((hasDerivAt_id φ).ofReal_comp.mul_const Complex.I).const_add (a : ℂ)
  exact h2.comp_hasDerivAt φ h3

/-- A slice begins and ends on the Lagrangian. -/
theorem IsBoundedCurve.slice_mem_cone :
    U (a + (0 : ℝ) * Complex.I) ∈ L ∧ U (a + Real.pi * Complex.I) ∈ L := by
  constructor <;> refine hU.boundary ⟨neckDepth_pos_iff.2 (by simpa using ⟨ha, ha'⟩), ?_⟩ <;>
    simp [frontier_endStrip]

end

section

variable (hu : IsBoundedCurve T L R upperHalf {z | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} u)
  (ha : t < a) (ha' : a < t')
include hu ha ha'

/-- The velocity of a slice in the coordinate of the half plane. -/
theorem IsBoundedCurve.fderivWithin_slice {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) :
    fderivWithin ℝ (fun w => u (x + Complex.exp w)) endStrip (a + φ * Complex.I) Complex.I =
      fderivWithin ℝ u upperHalf (x + Complex.exp (a + φ * Complex.I))
        (Complex.exp (a + φ * Complex.I) * Complex.I) := by
  have h1 := fderivWithin_comp_apply (h := fun w => x + Complex.exp w) hu.contDiffOn hu.isOpen
    uniqueDiffOn_endStrip (isOpen_neckDepth t t')
    (Complex.differentiable_exp.const_add _).differentiableOn
    (fun w hw => ⟨exp_mem_annulus hw.1 x, exp_mem_upperHalf hw.2 x⟩) (slice_mem ha ha' hφ) Complex.I
  rwa [((Complex.hasDerivAt_exp _).const_add (x : ℂ)).deriv] at h1

/-- The energy density of a slice in the coordinate of the half plane. -/
theorem IsBoundedCurve.density_slice {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) :
    T.density endStrip (fun w => u (x + Complex.exp w)) (a + φ * Complex.I) =
      ‖Complex.exp (a + φ * Complex.I)‖ ^ 2 *
        T.density upperHalf u (x + Complex.exp (a + φ * Complex.I)) := by
  have h1 := Target.density_comp (T := T) (h := fun w => x + Complex.exp w) hu.contDiffOn hu.isOpen
    uniqueDiffOn_endStrip (isOpen_neckDepth t t')
    (Complex.differentiable_exp.const_add _).differentiableOn
    (fun w hw => ⟨exp_mem_annulus hw.1 x, exp_mem_upperHalf hw.2 x⟩) (slice_mem ha ha' hφ)
  rwa [((Complex.hasDerivAt_exp _).const_add (x : ℂ)).deriv] at h1

/-- The action of a half circle in the coordinate of the strip. -/
theorem IsBoundedCurve.halfAction_eq :
    T.halfAction u x (Real.exp a) = ∫ φ in (0 : ℝ)..Real.pi,
      T.form (u (x + Complex.exp (a + φ * Complex.I)))
        (fderivWithin ℝ (fun w => u (x + Complex.exp w)) endStrip (a + φ * Complex.I)
          Complex.I) := by
  refine intervalIntegral.integral_congr fun φ hφ => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hφ
  beta_reduce
  rw [hu.fderivWithin_slice ha ha' hφ, Complex.exp_add, Complex.ofReal_exp]

/-- **The energy bounds the contact part** of the velocity of a slice. -/
theorem IsBoundedCurve.integral_contactPart_le {J : Phase → Phase →L[ℝ] Phase} {c : ℝ}
    (hJ : IsCylindrical J) (hT : T ∈ cylindricalTargets J) (hc : IsContactBound J R c) :
    c * ∫ φ in (0 : ℝ)..Real.pi, ‖contactPart (u (x + Complex.exp (a + φ * Complex.I)))
      (fderivWithin ℝ (fun w => u (x + Complex.exp w)) endStrip (a + φ * Complex.I)
        Complex.I)‖ ^ 2 ≤ ∫ φ in (0 : ℝ)..Real.pi,
          T.density endStrip (fun w => u (x + Complex.exp w)) (a + φ * Complex.I) := by
  have hπ := Real.pi_pos
  have hU := hu.comp_exp ((isFamily_cylindricalTargets hJ).apply_apply T hT)
  have hm {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) := slice_mem ha ha' hφ
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (μ := volume) hπ.le
    ((((continuousOn_contactPart (hU.contDiffOn_slice ha ha').continuousOn
      (hU.continuousOn_velocity ha ha') fun φ hφ => hU.mapsTo (hm hφ)).norm.pow 2).const_mul
        c).intervalIntegrable_of_Icc hπ.le)
    (((Target.continuousOn_density ((isFamily_cylindricalTargets hJ).contDiffOn_weight T hT)
      hU.contDiffOn hU.isOpen uniqueDiffOn_endStrip hU.mapsTo).comp (by fun_prop)
        fun φ hφ => hm hφ).intervalIntegrable_of_Icc hπ.le) fun φ hφ => ?_
  rw [hu.fderivWithin_slice ha ha' hφ, hu.density_slice ha ha' hφ]
  exact hJ.contactPart_le_density hT hc hu
    ⟨exp_mem_annulus (hm hφ).1 x, exp_mem_upperHalf (hm hφ).2 x⟩ _

end

end KnotContact.Compactness
