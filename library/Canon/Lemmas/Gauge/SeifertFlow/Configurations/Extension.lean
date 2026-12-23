/-
Maps from a punctured disc to `SU(2)` cut off away from the puncture.
-/
import Canon.Lemmas.Gauge.Holonomy.Section
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Cutting off a map from a punctured disc to `SU(2)`

A gauge transformation given near one puncture extends to the punctured plane by the identity away
from it: `SU(2)` is the unit sphere of `ℂ²`, and the positive and negative multiples of the values
of a map of the plane miss some direction, through which one can pass to the identity.

## Main results

* `Gauge.SeifertFlow.exists_cutoff_specialUnitary`: the extension.
-/

open Set Metric
open scoped ContDiff Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

noncomputable section

namespace Gauge.SeifertFlow

/-- **Cutting off in `SU(2)`.** A smooth map `f` from a punctured disc of radius `R` to `SU(2)`
agrees near the puncture with a map of the punctured plane which is the identity from the radius
`R / 2` on. -/
theorem exists_cutoff_specialUnitary {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R \ {0}))
    (hmem : ∀ z ∈ ball (0 : ℂ) R \ {0}, f z ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ S : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ ∞ S {0}ᶜ ∧
      (∀ z, z ≠ 0 → S z ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ z, z ≠ 0 → ‖z‖ < R / 4 → S z = f z) ∧ ∀ z, R / 2 ≤ ‖z‖ → S z = 1 := by
  classical
  let b₀ : ContDiffBump (0 : ℂ) := ⟨R / 16, R / 8, by positivity, by linarith⟩
  let b₁ : ContDiffBump (0 : ℂ) := ⟨R / 4, 3 * R / 8, by positivity, by linarith⟩
  let b₂ : ContDiffBump (0 : ℂ) := ⟨3 * R / 8, R / 2, by positivity, by linarith⟩
  let b₃ : ContDiffBump (0 : ℂ) := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hnorm : ∀ z : ℂ, dist z 0 = ‖z‖ := fun z => dist_zero_right z
  let col : ℂ → Fin 2 → ℂ := fun z i => f z i 0
  have hcol : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → ContDiffAt ℝ ∞ col z := fun z h0 hR' =>
    contDiffAt_pi.2 fun i =>
      ((LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℂ i 0)).contDiff.contDiffAt.comp z
          (hf.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
            ⟨mem_ball_zero_iff.2 hR', h0⟩)) :)
  -- the rays through the values in the annulus, as values of a map of the plane times the line
  let F : ℂ × ℝ → Fin 2 → ℂ := fun q => (q.2 * (b₃ q.1 * (1 - b₀ q.1))) • col q.1
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    have hc : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.2 * (b₃ q.1 * (1 - b₀ q.1)) :=
      contDiff_snd.mul ((b₃.contDiff.comp contDiff_fst).mul
        (contDiff_const.sub (b₀.contDiff.comp contDiff_fst)))
    by_cases h : q.1 ≠ 0 ∧ ‖q.1‖ < R
    · exact (hc.contDiffAt.smul ((hcol q.1 h.1 h.2).comp q contDiffAt_fst)).of_le
        (by norm_cast)
    · refine (contDiffAt_const (c := (0 : Fin 2 → ℂ))).congr_of_eventuallyEq ?_
      have hnear : ∀ᶠ p : ℂ × ℝ in nhds q, b₃ p.1 * (1 - b₀ p.1) = 0 := by
        rw [not_and_or, not_not, not_lt] at h
        rcases h with h | h
        · filter_upwards [(continuous_fst.norm).continuousAt.eventually_lt continuousAt_const
            (show ‖q.1‖ < R / 16 by rw [h, norm_zero]; positivity)] with p hp
          rw [b₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp.le), sub_self, mul_zero]
        · filter_upwards [continuousAt_const.eventually_lt (continuous_fst.norm).continuousAt
            (show 3 * R / 4 < ‖q.1‖ by linarith)] with p hp
          rw [b₃.zero_of_le_dist (by rw [hnorm]; exact hp.le), zero_mul]
      filter_upwards [hnear] with p hp
      simp [F, hp]
  -- a direction off these rays and off the first axis
  let e : Fin 2 → ℂ := ![1, 0]
  have hdim : dimH (range F ∪ range fun r : ℝ => r • e) <
      (Module.finrank ℝ (Fin 2 → ℂ) : ENNReal) := by
    rw [dimH_union]
    refine max_lt (hF.dimH_range_le.trans_lt (Nat.cast_lt.2 ?_))
      ((contDiff_id.smul contDiff_const).dimH_range_le.trans_lt (Nat.cast_lt.2 ?_)) <;>
    simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  obtain ⟨p, hp⟩ := (dense_compl_of_dimH_lt_finrank hdim).nonempty
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists] at hp
  -- the path through that direction to the first axis
  let w : ℂ → Fin 2 → ℂ := fun z => b₁ z • col z + (b₂ z - b₁ z) • p + (1 - b₂ z) • e
  have hb₂ : ∀ z : ℂ, ‖z‖ ≤ 3 * R / 8 → b₂ z = 1 := fun z hz =>
    b₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
  have hb₁ : ∀ z : ℂ, 3 * R / 8 ≤ ‖z‖ → b₁ z = 0 := fun z hz =>
    b₁.zero_of_le_dist (by rw [hnorm]; exact hz)
  have hin : ∀ z : ℂ, ‖z‖ ≤ R / 4 → w z = col z := fun z hz => by
    simp [w, hb₂ z (by linarith), b₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)]
  have hout : ∀ z : ℂ, R / 2 ≤ ‖z‖ → w z = e := fun z hz => by
    simp [w, hb₁ z (by linarith), b₂.zero_of_le_dist (show b₂.rOut ≤ dist z 0 by
      rw [hnorm]; exact hz)]
  have hcolne : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → col z ≠ 0 := fun z h0 hR' h => by
    have hu := Matrix.mem_unitaryGroup_iff'.1
      (hmem z ⟨mem_ball_zero_iff.2 hR', h0⟩).1
    have h00 := congrFun (congrFun hu 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      show f z 0 0 = 0 from congrFun h 0, show f z 1 0 = 0 from congrFun h 1] at h00
  have hw : ∀ z : ℂ, z ≠ 0 → w z ≠ 0 := by
    intro z h0 h
    rcases le_or_gt ‖z‖ (3 * R / 8) with hz | hz
    · simp only [w, hb₂ z hz, sub_self, zero_smul, add_zero] at h
      rcases eq_or_ne (b₁ z) 1 with h1 | h1
      · simp only [h1, one_smul, sub_self, zero_smul, add_zero] at h
        exact hcolne z h0 (by linarith) h
      · have hz' : R / 4 < ‖z‖ := lt_of_not_ge fun hle =>
          h1 (b₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hle))
        refine hp.1 (z, -(1 - b₁ z)⁻¹ * b₁ z) ?_
        have hb : b₃ z * (1 - b₀ z) = 1 := by
          rw [b₃.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show ‖z‖ ≤ R / 2 by linarith)),
            b₀.zero_of_le_dist (show R / 8 ≤ dist z 0 by rw [hnorm]; linarith)]
          norm_num
        simp only [F, hb, mul_one]
        rw [mul_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_smul, neg_neg,
          inv_smul_smul₀ (sub_ne_zero.2 h1.symm)]
    · simp only [w, hb₁ z hz.le, zero_smul, zero_add, sub_zero] at h
      rcases eq_or_ne (b₂ z) 0 with h2 | h2
      · simp [h2, e] at h
      · refine hp.2 (-(b₂ z)⁻¹ * (1 - b₂ z)) ?_
        rw [mul_smul, eq_neg_of_add_eq_zero_right h, smul_neg, neg_smul, neg_neg,
          inv_smul_smul₀ h2]
  have hwd : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ w z := fun z h0 => by
    refine ((ContDiffAt.add ?_ ((b₂.contDiff.sub b₁.contDiff).smul contDiff_const).contDiffAt).add
      ((contDiff_const.sub b₂.contDiff).smul contDiff_const).contDiffAt)
    by_cases hz : ‖z‖ < R
    · exact b₁.contDiff.contDiffAt.smul (hcol z h0 hz)
    · refine (contDiffAt_const (c := (0 : Fin 2 → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
        (show 3 * R / 8 < ‖z‖ by linarith [not_lt.1 hz])] with y hy
      rw [hb₁ y hy.le, zero_smul]
  have he : (e : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (α := ℂ) (congrFun h 0)
  have hframe : (unitFrame e : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [coe_unitFrame he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, columnMatrix, columnNormSq]
  refine ⟨fun z => unitFrame (w z), fun z hz => ?_, fun z _ => (unitFrame (w z)).2,
    fun z h0 hz => ?_, fun z hz => by simp only [hout z hz, hframe]⟩
  · exact ((contDiffAt_unitFrame (hw z hz)).comp z (hwd z hz)).contDiffWithinAt
  · have hm := hmem z ⟨mem_ball_zero_iff.2 (by linarith), h0⟩
    have h := (unitFrame_mulVec ⟨f z, hm⟩ he).2
    have hce : (f z) *ᵥ e = col z := by
      funext i
      simp [col, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [hin z hz.le]
    rw [← hce, h, Submonoid.coe_mul, hframe, mul_one]

end Gauge.SeifertFlow

end
