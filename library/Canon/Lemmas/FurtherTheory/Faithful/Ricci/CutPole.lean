/-
The pole on the diagonal of the half-plane, cut off.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The cut-off pole

A cut-off around the diagonal of the half-plane and its product with the pole `1 / (π (z - w))`.

## Main definitions

* `FurtherTheory.Faithful.diagCutoff`: the cut-off.
* `FurtherTheory.Faithful.cutPole`: the cut-off pole.
* `FurtherTheory.Faithful.cutPoleBar`: its derivative `∂̄`, a smooth function.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- A smooth function of a point of the plane and one of the half-plane that is one near the
diagonal and vanishes at points far apart. -/
def diagCutoff (z w : ℂ) : ℝ :=
  Real.smoothTransition (2 - 8 * (dist z w ^ 2 / w.im ^ 2))

variable {z w : ℂ}

/-- The difference of two translated points. -/
theorem moebius_sub_moebius (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) :
    moebius a z - moebius a w =
      (z - w) / (((a 1 0 : ℂ) * z + (a 1 1 : ℂ)) * ((a 1 0 : ℂ) * w + (a 1 1 : ℂ))) := by
  have h : (a 0 0 : ℂ) * (a 1 1 : ℂ) - (a 0 1 : ℂ) * (a 1 0 : ℂ) = 1 := by
    have := a.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [moebius, moebius, div_sub_div _ _ (denom_moebius_ne_zero a hz) (denom_moebius_ne_zero a hw)]
  congr 1
  linear_combination (z - w) * h

/-- The cut-off is smooth. -/
theorem contDiffAt_diagCutoff (hw : w ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => diagCutoff p.1 p.2) (z, w) := by
  refine Real.smoothTransition.contDiffAt.comp (z, w) (contDiffAt_const.sub
    (contDiffAt_const.mul (ContDiffAt.div ?_ ?_ ?_)))
  · simp only [dist_eq_norm]
    exact (contDiffAt_fst.sub contDiffAt_snd).norm_sq ℝ
  · exact (imCLM.contDiff.contDiffAt.comp (z, w) contDiffAt_snd).pow 2
  · exact pow_ne_zero 2 (show 0 < w.im from hw).ne'

/-- Near the diagonal the cut-off is one. -/
theorem eventually_diagCutoff_eq_one (hz : z ∈ upperHalfPlaneSet) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), diagCutoff p.1 p.2 = 1 := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => dist p.1 p.2 ^ 2 / p.2.im ^ 2) (z, z) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 (show 0 < z.im from hz).ne')
  have h0 : (fun p : ℂ × ℂ => dist p.1 p.2 ^ 2 / p.2.im ^ 2) (z, z) < 8⁻¹ := by
    simp
  filter_upwards [hc.eventually (gt_mem_nhds h0)] with p hp
  refine Real.smoothTransition.one_of_one_le ?_
  linarith

/-- For the points near a given one the cut-off vanishes outside one compact set. -/
theorem exists_isCompact_diagCutoff (hw : w ∈ upperHalfPlaneSet) :
    ∃ L, IsCompact L ∧ L ⊆ upperHalfPlaneSet ∧ ∀ᶠ v in 𝓝 w, ∀ u, diagCutoff u v ≠ 0 → u ∈ L := by
  have h0 : 0 < w.im := hw
  refine ⟨Metric.closedBall w (3 / 4 * w.im), isCompact_closedBall _ _, fun u hu => ?_, ?_⟩
  · have h1 := (abs_im_le_norm (u - w)).trans (mem_closedBall_iff_norm.1 hu)
    rw [sub_im, abs_le] at h1
    exact show 0 < u.im by linarith [h1.1]
  · filter_upwards [Metric.ball_mem_nhds w (show 0 < w.im / 6 by linarith)] with v hv u hu
    have h1 := (abs_im_le_norm (v - w)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [sub_im, abs_lt] at h1
    have h2 : 0 < v.im := by linarith [h1.1]
    have h3 := mt Real.smoothTransition.zero_of_nonpos hu
    have h4 : dist u v ^ 2 / v.im ^ 2 < (1 / 2) ^ 2 := by linarith
    rw [← div_pow, pow_lt_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero,
      div_lt_iff₀ h2] at h4
    exact (dist_triangle u v w).trans (by linarith [Metric.mem_ball.1 hv, h1.2])

section Parameter

variable {Q V : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {f : Q → ℂ → V} {q : Q}

/-- The derivatives `∂` and `∂̄` of a function that is smooth in its variable and a parameter are
smooth in both. -/
theorem contDiffAt_dz_param (hf : ContDiffAt ℝ ∞ (fun p : Q × ℂ => f p.1 p.2) (q, z)) :
    ContDiffAt ℝ ∞ (fun p : Q × ℂ => dz (f p.1) p.2) (q, z) ∧
      ContDiffAt ℝ ∞ (fun p : Q × ℂ => dzbar (f p.1) p.2) (q, z) := by
  have h : ContDiffAt ℝ ∞ (fun p : Q × ℂ => fderiv ℝ (f p.1) p.2) (q, z) :=
    ContDiffAt.fderiv (f := fun (p : Q × ℂ) => f p.1) (n := ∞) (hf.comp ((q, z), z)
      (f := fun x : (Q × ℂ) × ℂ => (x.1.1, x.2)) (by fun_prop)) contDiffAt_snd (by simp)
  have hv : ∀ v, ContDiffAt ℝ ∞ (fun p : Q × ℂ => fderiv ℝ (f p.1) p.2 v) (q, z) := fun v =>
    h.clm_apply contDiffAt_const
  exact ⟨((hv 1).sub ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ),
    ((hv 1).add ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ)⟩

end Parameter

/-- The pole on the diagonal, cut off. -/
def cutPole (z w : ℂ) : ℂ :=
  diagCutoff z w * (Real.pi * (z - w))⁻¹

/-- The derivative `∂̄` of the cut-off pole off the diagonal. -/
def cutPoleBar (z w : ℂ) : ℂ :=
  dzbar (fun u => (diagCutoff u w : ℂ)) z * (Real.pi * (z - w))⁻¹

/-- The pole is smooth off the diagonal. -/
theorem contDiffAt_pole (h : z ≠ w) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (Real.pi * (p.1 - p.2) : ℂ)⁻¹) (z, w) :=
  (contDiffAt_const.mul (contDiffAt_fst.sub contDiffAt_snd)).inv
    (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (sub_ne_zero.2 h))

/-- The cut-off pole is smooth off the diagonal. -/
theorem contDiffAt_cutPole (hw : w ∈ upperHalfPlaneSet) (h : z ≠ w) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => cutPole p.1 p.2) (z, w) :=
  (ofRealCLM.contDiff.contDiffAt.comp (z, w) (contDiffAt_diagCutoff hw)).mul (contDiffAt_pole h)

/-- Near the diagonal the cut-off pole is the pole. -/
theorem eventually_cutPole_eq (hz : z ∈ upperHalfPlaneSet) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), cutPole p.1 p.2 = (Real.pi * (p.1 - p.2) : ℂ)⁻¹ :=
  (eventually_diagCutoff_eq_one hz).mono fun p hp => by rw [cutPole, hp, ofReal_one, one_mul]

/-- The derivative of the cut-off pole off the diagonal is smooth everywhere. -/
theorem contDiffAt_cutPoleBar (hw : w ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => cutPoleBar p.1 p.2) (z, w) := by
  rcases eq_or_ne z w with rfl | h
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(eventually_diagCutoff_eq_one hw).eventually_nhds] with p hp
    have e : (fun u => (diagCutoff u p.2 : ℂ)) =ᶠ[𝓝 p.1] fun _ => 1 := by
      filter_upwards [(Continuous.prodMk_left p.2).continuousAt.eventually hp] with u hu
      exact congrArg _ hu
    rw [cutPoleBar, (dz_congr e).2]
    simp [dzbar]
  · refine ContDiffAt.mul ?_ (contDiffAt_pole h)
    have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (diagCutoff p.2 p.1 : ℂ)) (w, z) :=
      ofRealCLM.contDiff.contDiffAt.comp (w, z) ((contDiffAt_diagCutoff hw).comp (w, z)
        (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop))
    exact (contDiffAt_dz_param (f := fun w u => (diagCutoff u w : ℂ)) h1).2.comp (z, w)
      (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop)

/-- The derivative `∂̄` of the cut-off pole. -/
theorem dzbar_cutPole (hw : w ∈ upperHalfPlaneSet) (h : z ≠ w) :
    dzbar (fun u => cutPole u w) z = cutPoleBar z w := by
  have h1 : DifferentiableAt ℝ (fun u => (diagCutoff u w : ℂ)) z :=
    (ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_diagCutoff hw).comp z
      (f := fun u : ℂ => (u, w)) (by fun_prop))).differentiableAt (by simp)
  have h2 : DifferentiableAt ℂ (fun u : ℂ => (Real.pi * (u - w) : ℂ)⁻¹) z :=
    ((differentiableAt_const _).mul (differentiableAt_id.sub_const w)).inv
      (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (sub_ne_zero.2 h))
  unfold cutPole cutPoleBar
  rw [dzbar_eq_wirtingerBar, dzbar_eq_wirtingerBar, (wirtinger_mul h1 (h2.restrictScalars ℝ)).2,
    (wirtinger_of_differentiableAt h2).2]
  ring

/-- The pole as a one-form in the second variable is invariant up to a function of this variable. -/
theorem deriv_moebius_mul_pole (a : SL(2, ℝ)) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : z ≠ w) :
    deriv (moebius a) w * (Real.pi * (moebius a z - moebius a w) : ℂ)⁻¹ =
      (Real.pi * (z - w) : ℂ)⁻¹ + (a 1 0 : ℂ) / (Real.pi * ((a 1 0 : ℂ) * w + (a 1 1 : ℂ))) := by
  have h1 := denom_moebius_ne_zero a hz
  have h2 := denom_moebius_ne_zero a hw
  have h3 := sub_ne_zero.2 h
  have h4 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [moebius_sub_moebius a hz hw, (hasDerivAt_moebius a hw).deriv]
  field_simp
  ring

/-- Where the cut-off vanishes, so do the cut-off pole and its derivative. -/
theorem cutPole_eq_zero (hw : w ∈ upperHalfPlaneSet) (h : diagCutoff z w = 0) :
    cutPole z w = 0 ∧ cutPoleBar z w = 0 := by
  refine ⟨by rw [cutPole, h, ofReal_zero, zero_mul], ?_⟩
  have h1 : IsLocalMin (fun u => diagCutoff u w) z := Eventually.of_forall fun u =>
    h.trans_le (Real.smoothTransition.nonneg _)
  have h2 := (((contDiffAt_diagCutoff hw).comp z (f := fun u : ℂ => (u, w))
    (by fun_prop)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun u => (diagCutoff u w : ℂ)) _ z := ofRealCLM.hasFDerivAt.comp z h2
  rw [cutPoleBar, dzbar, h3.fderiv, show fderiv ℝ ((fun p : ℂ × ℂ => diagCutoff p.1 p.2) ∘
    fun u => (u, w)) z = 0 from h1.fderiv_eq_zero]
  simp

end FurtherTheory.Faithful
