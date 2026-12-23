/-
The vector spaces on which the linearised equation of a disc acts.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ExpDecay
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauge
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothTests

/-!
# Spaces of sections of a disc

The admitted sections and the admitted right-hand sides of a linear problem on the half plane with
punctures form vector spaces, and the operator is linear.

## Main definitions

* `KnotContact.discSectionSpace`, `KnotContact.discTargetSpace`

## Main results

* `KnotContact.dbarOperator_add`, `KnotContact.dbarOperator_smul`
* `KnotContact.mem_discTargets_of_isCompact`: maps that vanish near the ends.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ R R' : ℝ} {f g : ℂ → E}

/-- The sum of smooth maps that decay exponentially. -/
theorem IsExpDecaying.add (hf : IsExpDecaying σ f) (hg : IsExpDecaying σ g)
    (hfs : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re})
    (hgs : ContDiffOn ℝ ∞ g {w ∈ endStrip | R' ≤ σ * w.re}) : IsExpDecaying σ (f + g) := by
  intro n
  obtain ⟨δ, hδ, C, N, hC⟩ := hf n
  obtain ⟨δ', hδ', C', N', hC'⟩ := hg n
  refine ⟨min δ δ', lt_min hδ hδ', |C| + |C'|, max (max N N') (|R| + |R'| + 1), fun w hw hwR => ?_⟩
  have h1 : |R| + |R'| + 1 ≤ σ * w.re := (le_max_right _ _).trans hwR
  have h2 : R < σ * w.re := by linarith [le_abs_self R, abs_nonneg R']
  have h2' : R' < σ * w.re := by linarith [le_abs_self R', abs_nonneg R]
  have h3 : 0 ≤ σ * w.re := by linarith [abs_nonneg R, abs_nonneg R']
  have h4 : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [iteratedFDerivWithin_add_apply ((contDiffWithinAt_of_end hfs hw h2).of_le h4)
    ((contDiffWithinAt_of_end hgs hw h2').of_le h4) uniqueDiffOn_endStrip hw, add_mul]
  refine norm_add_le_of_le ((hC w hw ((le_max_left _ _).trans ((le_max_left _ _).trans hwR))).trans
    ?_) ((hC' w hw ((le_max_right _ _).trans ((le_max_left _ _).trans hwR))).trans ?_)
  · refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) h3
  · refine mul_le_mul (le_abs_self C') (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C')
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) h3

/-- Multiples of smooth maps that decay exponentially. -/
theorem IsExpDecaying.const_smul (hf : IsExpDecaying σ f)
    (hfs : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re}) (c : ℝ) : IsExpDecaying σ (c • f) := by
  intro n
  obtain ⟨δ, hδ, C, N, hC⟩ := hf n
  refine ⟨δ, hδ, |c| * C, max N (R + 1), fun w hw hwR => ?_⟩
  have h2 : R < σ * w.re := by linarith [(le_max_right _ _).trans hwR]
  rw [iteratedFDerivWithin_const_smul_apply ((contDiffWithinAt_of_end hfs hw h2).of_le
    (by exact_mod_cast le_top)) uniqueDiffOn_endStrip hw, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC w hw ((le_max_left _ _).trans hwR)) (abs_nonneg c)

theorem isExpDecaying_zero (σ : ℝ) : IsExpDecaying σ fun _ => (0 : E) := fun n =>
  ⟨1, one_pos, 0, 0, fun w _ _ => by rw [iteratedFDerivWithin_fun_zero]; simp⟩

end Decay

variable {k : ℕ} {x : Fin k → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exp_mem_upperHalf {w : ℂ} (hw : w ∈ endStrip) : Complex.exp w ∈ upperHalf := by
  rw [upperHalf, mem_ofPred_eq, Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2)

theorem contDiff_conj_exp : ContDiff ℝ ∞ fun w => (starRingEnd ℂ) (Complex.exp w) :=
  Complex.conjCLE.contDiff.comp Complex.contDiff_exp

/-- A smooth map of the half plane with punctures is smooth in the strip coordinate of an end. -/
theorem exists_contDiffOn_end {ξ : ℂ → E} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x)) (i : Fin k) :
    ∃ R, ContDiffOn ℝ ∞ (fun w => ξ (x i + Complex.exp w)) {w ∈ endStrip | R ≤ -1 * w.re} := by
  have h1 : ∀ᶠ R in atTop, ∀ j, x j ≠ x i → Real.exp (-R) < |x j - x i| :=
    eventually_all.2 fun j => by
      by_cases h : x j = x i
      · exact .of_forall fun _ h' => (h' h).elim
      · filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
          (abs_pos.2 (sub_ne_zero.2 h))] with R hR _ using hR
  obtain ⟨R, hR⟩ := h1.exists
  refine ⟨R, hξ.comp (contDiff_const.add Complex.contDiff_exp).contDiffOn
    fun w hw => ⟨?_, fun j hj => ?_⟩⟩
  · have := exp_mem_upperHalf hw.1
    simpa [upperHalf] using this
  · have h2 : Complex.exp w = ((x j - x i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← hj, add_sub_cancel_left]
    have h3 : x j ≠ x i := fun h =>
      Complex.exp_ne_zero w (by rw [h2, h, sub_self, Complex.ofReal_zero])
    have h4 := congrArg norm h2
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h4
    have h5 : w.re ≤ -R := by linarith [hw.2]
    exact ((hR j h3).trans_eq h4.symm).not_ge (Real.exp_le_exp.2 h5)

/-- A smooth map of the half plane with punctures is smooth in the strip coordinate of infinity. -/
theorem exists_contDiffOn_top {ξ : ℂ → E} (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x)) :
    ∃ R, ContDiffOn ℝ ∞ (fun w => ξ (Complex.exp w)) {w ∈ endStrip | R ≤ 1 * w.re} := by
  have h1 : ∀ᶠ R in atTop, ∀ j, |x j| < Real.exp R :=
    eventually_all.2 fun j => Real.tendsto_exp_atTop.eventually_gt_atTop _
  obtain ⟨R, hR⟩ := h1.exists
  refine ⟨R, hξ.comp Complex.contDiff_exp.contDiffOn
    fun w hw => ⟨exp_mem_upperHalf hw.1, fun j hj => ?_⟩⟩
  have h4 := congrArg norm hj
  rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h4
  have h5 : R ≤ w.re := by linarith [hw.2]
  exact ((hR j).trans_le (Real.exp_le_exp.2 h5)).ne' h4

/-- The admitted right-hand sides. -/
def discTargetSpace (x : Fin k → ℝ) : Submodule ℝ (ℂ → Vec) where
  carrier := discTargets x
  zero_mem' := by
    refine ⟨fun _ _ => rfl, contDiffOn_const, fun i => ?_, ?_⟩ <;>
      simp only [Pi.zero_apply, smul_zero, isExpDecaying_zero]
  add_mem' := by
    rintro f g ⟨hf, hfs, hfe, hft⟩ ⟨hg, hgs, hge, hgt⟩
    refine ⟨fun z hz => by rw [Pi.add_apply, hf z hz, hg z hz, add_zero], hfs.add hgs,
      fun i => ?_, ?_⟩
    · obtain ⟨R, hR⟩ := exists_contDiffOn_end hfs i
      obtain ⟨R', hR'⟩ := exists_contDiffOn_end hgs i
      simp only [Pi.add_apply, smul_add]
      exact (hfe i).add (hge i) (contDiff_conj_exp.contDiffOn.smul hR)
        (contDiff_conj_exp.contDiffOn.smul hR')
    · obtain ⟨R, hR⟩ := exists_contDiffOn_top hfs
      obtain ⟨R', hR'⟩ := exists_contDiffOn_top hgs
      simp only [Pi.add_apply, smul_add]
      exact hft.add hgt (contDiff_conj_exp.contDiffOn.smul hR)
        (contDiff_conj_exp.contDiffOn.smul hR')
  smul_mem' := by
    rintro c f ⟨hf, hfs, hfe, hft⟩
    refine ⟨fun z hz => by rw [Pi.smul_apply, hf z hz, smul_zero], contDiffOn_const.smul hfs,
      fun i => ?_, ?_⟩
    · obtain ⟨R, hR⟩ := exists_contDiffOn_end hfs i
      simp only [Pi.smul_apply, smul_comm _ c]
      exact (hfe i).const_smul (contDiff_conj_exp.contDiffOn.smul hR) c
    · obtain ⟨R, hR⟩ := exists_contDiffOn_top hfs
      simp only [Pi.smul_apply, smul_comm _ c]
      exact hft.const_smul (contDiff_conj_exp.contDiffOn.smul hR) c

/-- The admitted sections. -/
def discSectionSpace (x : Fin k → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (r : Vec) :
    Submodule ℝ (ℂ → Vec) where
  carrier := discSections x F r
  zero_mem' := by
    refine ⟨fun _ _ => rfl, contDiffOn_const, fun s _ => ⟨0, map_zero _⟩, fun i =>
      isExpDecaying_zero _, 0, ?_⟩
    simp only [Pi.zero_apply, zero_smul, sub_zero, isExpDecaying_zero]
  add_mem' := by
    rintro f g ⟨hf, hfs, hfF, hfe, a, hft⟩ ⟨hg, hgs, hgF, hge, b, hgt⟩
    refine ⟨fun z hz => by rw [Pi.add_apply, hf z hz, hg z hz, add_zero], hfs.add hgs,
      fun s hs => ?_, fun i => ?_, a + b, ?_⟩
    · exact (F s).range.add_mem (hfF s hs) (hgF s hs)
    · obtain ⟨R, hR⟩ := exists_contDiffOn_end hfs i
      obtain ⟨R', hR'⟩ := exists_contDiffOn_end hgs i
      exact (hfe i).add (hge i) hR hR'
    · obtain ⟨R, hR⟩ := exists_contDiffOn_top hfs
      obtain ⟨R', hR'⟩ := exists_contDiffOn_top hgs
      simp only [Pi.add_apply, add_smul, add_sub_add_comm]
      exact hft.add hgt (hR.sub contDiffOn_const) (hR'.sub contDiffOn_const)
  smul_mem' := by
    rintro c f ⟨hf, hfs, hfF, hfe, a, hft⟩
    refine ⟨fun z hz => by rw [Pi.smul_apply, hf z hz, smul_zero], contDiffOn_const.smul hfs,
      fun s hs => ?_, fun i => ?_, c * a, ?_⟩
    · exact Submodule.smul_mem (F s).range c (hfF s hs)
    · obtain ⟨R, hR⟩ := exists_contDiffOn_end hfs i
      exact (hfe i).const_smul hR c
    · obtain ⟨R, hR⟩ := exists_contDiffOn_top hfs
      simp only [Pi.smul_apply, mul_smul, ← smul_sub]
      exact hft.const_smul (hR.sub contDiffOn_const) c

/-- Smooth maps that vanish near the ends are admitted right-hand sides. -/
theorem mem_discTargets_of_isCompact {f : ℂ → Vec} (hf : ContDiffOn ℝ ∞ f (puncturedHalf x))
    {K : Set ℂ} (hK : IsCompact K) (hKx : K ⊆ puncturedHalf x) (h0 : ∀ z ∉ K, f z = 0) :
    f ∈ discTargets x := by
  refine ⟨fun z hz => h0 z fun h => hz (hKx h), hf, fun i => ?_, ?_⟩
  · obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (x i) fun h =>
      (hKx h).2 i rfl
    refine (isExpDecaying_zero _).congr (R := -Real.log ε) fun w _ hw => ?_
    rw [h0, smul_zero]
    refine hεK ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp,
      ← Real.lt_log_iff_exp_lt hε]
    linarith
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine (isExpDecaying_zero _).congr (R := R) fun w _ hw => ?_
    rw [h0, smul_zero]
    intro h
    have h1 := hR h
    rw [mem_closedBall_zero_iff, Complex.norm_exp] at h1
    linarith [Real.add_one_le_exp w.re]

theorem openTests_le_discTargetSpace (x : Fin k → ℝ) :
    ScaledHalfPlane.openTests Vec ≤ discTargetSpace x := by
  rintro f ⟨hf, K, hKi, hK, h0⟩
  refine mem_discTargets_of_isCompact hf.contDiffOn hK (fun z hz => ?_) h0
  have h1 : 0 < z.im := hKi hz
  exact ⟨h1.le, fun i hi => h1.ne' (by rw [hi, Complex.ofReal_im])⟩

section Operator

variable {B : ℂ → Vec →L[ℝ] Vec} {ξ η : ℂ → Vec}

theorem differentiableWithinAt_upperHalf (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x)) {z : ℂ}
    (hz : z ∈ puncturedHalf x) : DifferentiableWithinAt ℝ ξ upperHalf z :=
  ((hξ z hz).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt
    (by simp)

theorem dbarOperator_add (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x))
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf x)) :
    dbarOperator x B (ξ + η) = dbarOperator x B ξ + dbarOperator x B η := by
  ext1 z
  rw [Pi.add_apply]
  unfold dbarOperator
  split_ifs with hz
  · rw [fderivWithin_add (uniqueDiffOn_upperHalf z hz.1) (differentiableWithinAt_upperHalf hξ hz)
      (differentiableWithinAt_upperHalf hη hz)]
    simp only [add_apply, Pi.add_apply, map_add, smul_add]
    abel
  · rw [add_zero]

theorem dbarOperator_zero : dbarOperator x B 0 = 0 := by
  ext1 z
  simp [dbarOperator]

theorem dbarOperator_smul (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x)) (c : ℝ) :
    dbarOperator x B (c • ξ) = c • dbarOperator x B ξ := by
  ext1 z
  rw [Pi.smul_apply]
  unfold dbarOperator
  split_ifs with hz
  · rw [fderivWithin_const_smul (uniqueDiffOn_upperHalf z hz.1)
      (differentiableWithinAt_upperHalf hξ hz)]
    simp only [smul_apply, Pi.smul_apply, map_smul, smul_add, smul_comm c]
  · rw [smul_zero]

theorem dbarOperator_sub (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x))
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf x)) :
    dbarOperator x B (ξ - η) = dbarOperator x B ξ - dbarOperator x B η := by
  have h : ContDiffOn ℝ ∞ ((-1 : ℝ) • η) (puncturedHalf x) := contDiffOn_const.smul hη
  rw [sub_eq_add_neg, ← neg_one_smul ℝ η, dbarOperator_add hξ h, dbarOperator_smul hη, neg_one_smul,
    ← sub_eq_add_neg]

end Operator

end KnotContact

end
