/-
The pleated surface becomes flat off a disc.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LowPleat

/-!
# The pleated surface becomes flat off a disc

## Main results

* `FurtherProofs.PropertyP.IsRimmed.fderiv_low_ne_zero`: zero is a regular value of the functions
  between the surface with a small fold and the surface which is flat off a disc.
-/

open scoped ContDiff Topology
open Filter Real Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {c : ℂ → ℝ} {u : ℝ} {q : ℂ × ℝ}

/-- Not too close to the saddle the low fold grows with the time. -/
theorem exists_hasDerivAt_lowFold {z : ℂ} (hz : 1 / 1600 < saddleDist z) (t : ℝ) :
    ∃ a, 0 < a ∧ HasDerivAt (lowFold z) a t := by
  set e := saddleDist z + smoothTransition (4 * saddleDist z - 2) * (1 - saddleDist z) with he
  have h1 : 1 / 1600 < e := by
    rcases le_or_gt (saddleDist z) 1 with h | h
    · have := mul_nonneg (smoothTransition.nonneg (4 * saddleDist z - 2)) (sub_nonneg.2 h)
      linarith
    · rw [he, smoothTransition.one_of_one_le (by linarith)]
      norm_num
  have h2 : HasDerivAt (fun t : ℝ => 10 / 3 * t) (10 / 3) t := by
    simpa using (hasDerivAt_id t).const_mul (10 / 3 : ℝ)
  refine ⟨10 / 3 * ((3 * (10 / 3 * t) ^ 2 - 1) / 1600 + e), by nlinarith [sq_nonneg t], ?_⟩
  refine ((h2.mul ((((h2.fun_pow 2).sub_const 1).div_const 1600).add_const e)).congr_deriv
    ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · ring
  · simp only [lowFold, he, Pi.mul_apply]
    ring

/-- **The surface becomes flat off a disc.** -/
theorem IsRimmed.fderiv_low_ne_zero (hc : IsRimmed c) (hq : q.1 ∈ markedPlane)
    (h0 : (1 - u) * lowPleat c q + u * flatPleat c q = 0) :
    fderiv ℝ (fun q => (1 - u) * lowPleat c q + u * flatPleat c q) q ≠ 0 := by
  set m : ℂ → ℝ := fun z => rimBump 30 1500 1 z *
    smoothTransition (332 * saddleDist z + 316 * saddleLevel z - 2)
  have hF (p : ℂ × ℝ) : (1 - u) * lowPleat c p + u * flatPleat c p =
      lowPleat c p - u * (m p.1 * mixedLevel c p.1) := by
    simp only [flatPleat, m]
    ring
  by_cases h1 : m =ᶠ[𝓝 q.1] 0
  · have h2 : (fun q => (1 - u) * lowPleat c q + u * flatPleat c q) =ᶠ[𝓝 q]
        fun q => (1 - 1) * levelPleat c q + 1 * lowPleat c q := by
      filter_upwards [continuous_fst.continuousAt.eventually h1] with p hp
      rw [hF, show m p.1 = 0 from hp]
      ring
    rw [h2.fderiv_eq]
    exact hc.fderiv_level_ne_zero (by simp) hq (h2.eq_of_nhds ▸ h0)
  -- the point lies in the middle
  have h2 := contDiff_saddleDist.continuous
  have h3 := contDiff_saddleLevel.continuous
  obtain ⟨h4, h5, h6⟩ : saddleDist q.1 ≤ 3 / 2 ∧ 1 / 1500 ≤ 1 - saddleLevel q.1 ^ 2 ∧
      1 / 1600 < saddleDist q.1 := by
    refine ⟨?_, ?_, ?_⟩ <;> by_contra! h <;> refine h1 ?_
    · filter_upwards [(isOpen_lt continuous_const h2).mem_nhds h] with z (hz : _ < _)
      exact mul_eq_zero_of_left (rimBump_eq_zero (.inl (by linarith))) _
    · have h4 : Continuous fun z => 1 - saddleLevel z ^ 2 := by fun_prop
      filter_upwards [(isOpen_lt h4 continuous_const).mem_nhds h] with z (hz : _ < _)
      exact mul_eq_zero_of_left (rimBump_eq_zero (.inr (by linarith))) _
    · filter_upwards [(isOpen_lt h2 continuous_const).mem_nhds (h.trans_lt
        (by norm_num : (1 / 1600 : ℝ) < 1 / 324))] with z (hz : _ < _)
      refine mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos ?_)
      rw [saddleDist] at hz ⊢
      rw [saddleLevel]
      linarith [neg_one_le_cos (2 * π * z.im)]
  obtain ⟨a, ha, h8⟩ := exists_hasDerivAt_lowFold h6 q.2
  have h9 : HasDerivAt
      (fun t => (1 - u) * lowPleat c (q.1, t) + u * flatPleat c (q.1, t)) a q.2 := by
    refine (h8.const_add (mixedLevel c q.1 - u * (m q.1 * mixedLevel c q.1))).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    simp only [hF]
    rw [lowPleat, levelPleat, rimBump, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith)]
    ring
  intro h10
  have h11 : DifferentiableAt ℝ (fun q => (1 - u) * lowPleat c q + u * flatPleat c q) q := by
    have h12 : {q : ℂ × ℝ | q.1 ∈ markedPlane} ∈ 𝓝 q :=
      continuous_fst.continuousAt (isOpen_markedPlane.mem_nhds hq)
    exact (((hc.contDiffOn_lowPleat.contDiffAt h12).differentiableAt (by simp)).const_mul _).add
      (((hc.contDiffOn_flatPleat.contDiffAt h12).differentiableAt (by simp)).const_mul _)
  exact ha.ne ((hasFDerivAt_zero_prod (h10 ▸ h11.hasFDerivAt)).2.unique h9)

end FurtherProofs.PropertyP
