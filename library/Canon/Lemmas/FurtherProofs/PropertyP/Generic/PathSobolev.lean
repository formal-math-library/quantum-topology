/-
Averages over the translates of a path improve integrability.
-/
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Averages over the translates of a path

The average of a function on `ℝ⁴` over the translates of an immersed path belongs to `L⁶` if the
derivative of the function is square integrable: on the slices across the path this is Sobolev's
inequality in dimension three.

## Main results

* `FurtherProofs.PropertyP.eLpNorm_lintegral_le_lintegral`: Minkowski's inequality for integrals.
* `FurtherProofs.PropertyP.exists_eLpNorm_path_le`: the estimate.
-/

open scoped ContDiff ENNReal NNReal Topology
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Minkowski's inequality for integrals.** -/
theorem lintegral_rpow_lintegral_le {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure Y} [SFinite μ] [SFinite ν] {U : S × Y → ℝ≥0∞} (hU : Measurable U)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hfin : ∫⁻ y, (∫⁻ s, U (s, y) ∂μ) ^ p ∂ν ≠ ⊤) :
    (∫⁻ y, (∫⁻ s, U (s, y) ∂μ) ^ p ∂ν) ^ (1 / p) ≤
      ∫⁻ s, (∫⁻ y, U (s, y) ^ p ∂ν) ^ (1 / p) ∂μ := by
  set f : Y → ℝ≥0∞ := fun y => ∫⁻ s, U (s, y) ∂μ with hf
  have hfm : Measurable f := hU.lintegral_prod_left'
  set J := ∫⁻ y, f y ^ p ∂ν with hJ
  rcases eq_or_ne J 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by have := hpq.pos; positivity)]
    exact zero_le
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have h1 : J = ∫⁻ s, ∫⁻ y, f y ^ (p - 1) * U (s, y) ∂ν ∂μ := by
    have h2 : ∀ y, f y ^ p = ∫⁻ s, f y ^ (p - 1) * U (s, y) ∂μ := fun y => by
      have h2' : Measurable fun s => U (s, y) := hU.comp measurable_prodMk_right
      rw [lintegral_const_mul _ h2']
      show _ = f y ^ (p - 1) * f y
      rcases eq_or_ne (f y) 0 with h | h
      · rw [h, ENNReal.zero_rpow_of_pos hp, mul_zero]
      rcases eq_or_ne (f y) ⊤ with h' | h'
      · rw [h', ENNReal.top_rpow_of_pos hp, ENNReal.top_rpow_of_pos hpq.sub_one_pos,
          ENNReal.top_mul_top]
      · conv_rhs => rw [← ENNReal.rpow_one (f y), ← ENNReal.rpow_mul, one_mul,
          ← ENNReal.rpow_add _ _ h h', sub_add_cancel]
    rw [hJ, lintegral_congr h2]
    exact (lintegral_lintegral_swap (f := fun s y => f y ^ (p - 1) * U (s, y))
      (((hfm.comp measurable_snd).pow_const _).mul hU).aemeasurable).symm
  have h3 : J ≤ J ^ (1 / q) * ∫⁻ s, (∫⁻ y, U (s, y) ^ p ∂ν) ^ (1 / p) ∂μ := by
    rw [← lintegral_const_mul _ ((hU.pow_const p).lintegral_prod_right'.pow_const _)]
    conv_lhs => rw [h1]
    refine lintegral_mono fun s => ?_
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm (hfm.pow_const _).aemeasurable
      (hU.comp measurable_prodMk_left).aemeasurable).trans_eq ?_
    congr 2
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
  have h4 : J ^ (1 / q) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, hfin]
  have h5 : J ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  refine (ENNReal.mul_le_mul_iff_right h4 h5).1 ?_
  refine le_trans (le_of_eq ?_) h3
  rw [← ENNReal.rpow_add _ _ h0 hfin, one_div, one_div, hpq.symm.inv_add_inv_eq_one,
    ENNReal.rpow_one]

/-- Minkowski's inequality for integrals in `L⁶`. -/
theorem eLpNorm_lintegral_le_lintegral {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    {μ : Measure S} {ν : Measure Y} [SFinite μ] [SFinite ν] {U : S × Y → ℝ≥0∞} (hU : Measurable U)
    (hfin : eLpNorm (fun y => ∫⁻ s, U (s, y) ∂μ) 6 ν ≠ ⊤) :
    eLpNorm (fun y => ∫⁻ s, U (s, y) ∂μ) 6 ν ≤ ∫⁻ s, eLpNorm (fun y => U (s, y)) 6 ν ∂μ := by
  have h : ∀ f : Y → ℝ≥0∞, eLpNorm f 6 ν = (∫⁻ y, f y ^ (6 : ℝ) ∂ν) ^ (1 / (6 : ℝ)) := fun f => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp
  simp only [h] at hfin ⊢
  refine lintegral_rpow_lintegral_le hU (p := 6) (q := 6 / 5)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) fun h1 => hfin ?_
  rw [h1]
  exact ENNReal.top_rpow_of_pos (by norm_num)

/-- The inclusion of the space across the coordinate `j`. -/
def across (j : Fin 4) : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => j.insertNth (α := fun _ => ℝ) 0 y
      map_add' := fun y z => by
        rw [← Fin.insertNth_add, add_zero]
      map_smul' := fun r y => by
        refine funext fun i => ?_
        refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp }

theorem norm_across_le (j : Fin 4) : ‖across j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  refine fun i => Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp [across]
  · simpa [across] using norm_le_pi_norm y k

theorem insertNth_eq (j : Fin 4) (t : ℝ) (y : Fin 3 → ℝ) :
    j.insertNth (α := fun _ => ℝ) t y = Pi.single j t + across j y := by
  refine funext fun i => Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp [across]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {β : (Fin 4 → ℝ) → V}

/-- **Sobolev's inequality on the slices** across a coordinate. -/
theorem eLpNorm_slice_le [FiniteDimensional ℝ V] (hβ : ContDiff ℝ 1 β)
    (hc : HasCompactSupport β) (j : Fin 4) (t : ℝ) :
    eLpNorm (fun y : Fin 3 → ℝ => β (j.insertNth (α := fun _ => ℝ) t y)) 6 volume ≤
      SNormLESNormFDerivOfEqConst V (volume : Measure (Fin 3 → ℝ)) 2 *
        eLpNorm (fun y : Fin 3 → ℝ => fderiv ℝ β (j.insertNth (α := fun _ => ℝ) t y)) 2 volume := by
  have h1 : ContDiff ℝ 1 fun y : Fin 3 → ℝ => Pi.single (M := fun _ => ℝ) j t + across j y :=
    contDiff_const.add (across j).contDiff
  have h2 : HasCompactSupport fun y : Fin 3 → ℝ => β (Pi.single j t + across j y) := by
    refine hc.comp_isClosedEmbedding (g := fun y : Fin 3 → ℝ =>
      Pi.single (M := fun _ => ℝ) j t + across j y) ?_
    refine Function.LeftInverse.isClosedEmbedding (f := fun z : Fin 4 → ℝ => j.removeNth z)
      (fun y => ?_) ?_ h1.continuous
    · rw [← insertNth_eq]
      exact funext fun i => by simp [Fin.removeNth]
    · exact continuous_pi fun i => continuous_apply _
  simp only [insertNth_eq]
  refine (eLpNorm_le_eLpNorm_fderiv_of_eq (F := V) volume (hβ.comp h1) h2 (p := 2) (p' := 6)
    (by norm_num) (by simp) (by simp; norm_num)).trans (mul_le_mul_right ?_ _)
  refine eLpNorm_mono fun y => ?_
  have h3 : HasFDerivAt (fun y : Fin 3 → ℝ => Pi.single (M := fun _ => ℝ) j t + across j y)
      (across j) y := (across j).hasFDerivAt.const_add _
  have h4 := ((hβ.differentiable (by simp)
    (Pi.single j t + across j y)).hasFDerivAt.comp y h3).fderiv
  refine (congrArg norm h4).le.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_across_le j)

variable {c : ℝ → Fin 4 → ℝ}

omit [NormedSpace ℝ V] in
theorem eLpNorm_slice_add (β : (Fin 4 → ℝ) → V) (hβ : Continuous β) (j : Fin 4) (t : ℝ)
    (v : Fin 4 → ℝ) :
    eLpNorm (fun y : Fin 3 → ℝ => ‖β (j.insertNth (α := fun _ => ℝ) t y + v)‖ₑ) 6 volume =
      eLpNorm (fun y : Fin 3 → ℝ => β (j.insertNth (α := fun _ => ℝ) (t + v j) y)) 6 volume := by
  have h1 : ∀ y : Fin 3 → ℝ, j.insertNth (α := fun _ => ℝ) t y + v =
      j.insertNth (α := fun _ => ℝ) (t + v j) (y + j.removeNth v) := fun y => by
    rw [Fin.insertNth_add, Fin.insertNth_self_removeNth]
  have h2 : Continuous fun y : Fin 3 → ℝ => β (j.insertNth (α := fun _ => ℝ) (t + v j) y) := by
    simp only [insertNth_eq]
    exact hβ.comp (by fun_prop)
  simp only [h1]
  rw [eLpNorm_enorm]
  exact eLpNorm_comp_measurePreserving h2.aestronglyMeasurable
    (measurePreserving_add_right volume (j.removeNth v))

/-- Integrals over a coordinate that moves with speed at least `δ`. -/
theorem lintegral_comp_le {g : ℝ → ℝ} (hg : Differentiable ℝ g) {T : Set ℝ} (hT : MeasurableSet T)
    {δ L : ℝ} (hδ : 0 < δ) (hd : ∀ s ∈ T, δ ≤ |deriv g s|) (hinj : InjOn g T)
    (hL : ∀ s ∈ T, |g s| ≤ L) {n : ℝ → ℝ≥0∞} (hn : Measurable n) :
    ∫⁻ s in T, n (g s) ≤
      ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (2 * L) ^ (1 / 2 : ℝ) * eLpNorm n 2 volume := by
  have h1 : ∀ s ∈ T, n (g s) ≤ ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal |deriv g s| * n (g s)) :=
    fun s hs => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine le_mul_of_one_le_left' ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_eq_div, one_le_div hδ]
      exact hd s hs
  have h2 := lintegral_image_eq_lintegral_abs_deriv_mul hT
    (fun s _ => (hg s).hasDerivAt.hasDerivWithinAt) hinj n
  have h3 : g '' T ⊆ Icc (-L) L := by
    rintro _ ⟨s, hs, rfl⟩
    exact abs_le.1 (hL s hs)
  have h4 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Icc (-L) L))
    (f := n) (p := 1) (q := 2) one_le_two hn.aestronglyMeasurable
  have h5 : volume.restrict (Icc (-L) L) univ = ENNReal.ofReal (2 * L) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    congr 1
    ring
  have h6 : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by norm_num
  rw [eLpNorm_one_eq_lintegral_enorm, h5, h6] at h4
  simp only [enorm_eq_self] at h4
  refine (setLIntegral_mono' hT h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h2, mul_assoc]
  refine mul_le_mul_right ((lintegral_mono_set h3).trans (h4.trans ?_)) _
  rw [mul_comm]
  exact mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _

theorem measurable_slice {F : (Fin 4 → ℝ) → ℝ≥0∞} (hF : Measurable F) (j : Fin 4) :
    Measurable fun z : ℝ × (Fin 3 → ℝ) => F (j.insertNth (α := fun _ => ℝ) z.1 z.2) :=
  hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) j).symm.measurable

/-- Integration over the slices. -/
theorem lintegral_slice {F : (Fin 4 → ℝ) → ℝ≥0∞} (hF : Measurable F) (j : Fin 4) :
    ∫⁻ p, F p = ∫⁻ t : ℝ, ∫⁻ y : Fin 3 → ℝ, F (j.insertNth (α := fun _ => ℝ) t y) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) j).symm
  rw [← h.lintegral_comp hF]
  exact lintegral_prod _ (measurable_slice hF j).aemeasurable

/-- The part of an immersed path on which the coordinate `j` moves. -/
theorem exists_eLpNorm_piece_le [FiniteDimensional ℝ V] (hc : ContDiff ℝ 1 c) {T : Set ℝ}
    (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1) {j : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ s ∈ T, δ ≤ |deriv (fun s => c s j) s|) (hinj : InjOn (fun s => c s j) T) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ β : (Fin 4 → ℝ) → V, ContDiff ℝ 1 β → HasCompactSupport β →
      eLpNorm (fun p => ∫⁻ s in T, ‖β (p + c s)‖ₑ) 6 (volume.restrict {p | |p j| ≤ R}) ≤
        C * eLpNorm (fderiv ℝ β) 2 volume := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  set S : ℝ≥0 := SNormLESNormFDerivOfEqConst V (volume : Measure (Fin 3 → ℝ)) 2 with hS
  set K : ℝ≥0∞ := S * (ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (2 * (|R| + L)) ^ (1 / 2 : ℝ)) with hK
  have hKtop : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hRtop : ENNReal.ofReal (2 * |R|) ^ (1 / 6 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨(ENNReal.ofReal (2 * |R|) ^ (1 / 6 : ℝ) * K).toNNReal, fun β hβ hβc => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top hRtop hKtop), mul_assoc]
  set D := eLpNorm (fderiv ℝ β) 2 volume with hD
  have hβd : Measurable fun p => ‖fderiv ℝ β p‖ₑ ^ (2 : ℝ) :=
    ((hβ.continuous_fderiv (by simp)).enorm.measurable).pow_const _
  have h2 : ∀ {X : Type} [MeasurableSpace X] {μ : Measure X}
      (g : X → (Fin 4 → ℝ) →L[ℝ] V), eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    fun g => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp
  set n : ℝ → ℝ≥0∞ := fun τ => eLpNorm
    (fun y : Fin 3 → ℝ => fderiv ℝ β (j.insertNth (α := fun _ => ℝ) τ y)) 2 volume with hn
  have hn2 : ∀ τ, n τ = (∫⁻ y : Fin 3 → ℝ,
      ‖fderiv ℝ β (j.insertNth (α := fun _ => ℝ) τ y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun τ => h2 _
  have hnm : Measurable n := by
    rw [funext hn2]
    exact (measurable_slice hβd j).lintegral_prod_right'.pow_const _
  have hnD : eLpNorm n 2 volume = D := by
    rw [hD, h2, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      lintegral_slice hβd j]
    congr 1
    · refine lintegral_congr fun τ => ?_
      rw [hn2, enorm_eq_self, ← ENNReal.rpow_mul]
      simp
  set f : (Fin 4 → ℝ) → ℝ≥0∞ := fun p => ∫⁻ s in T, ‖β (p + c s)‖ₑ with hf
  have hU : Measurable fun z : ℝ × (Fin 4 → ℝ) => ‖β (z.2 + c z.1)‖ₑ :=
    (hβ.continuous.comp (continuous_snd.add (hc.continuous.comp continuous_fst))).enorm.measurable
  have hfm : Measurable f := hU.lintegral_prod_left'
  obtain ⟨b, hb⟩ := hβ.continuous.bounded_above_of_compact_support hβc
  obtain ⟨r, hr⟩ := hβc.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
  have hfin : ∀ t : ℝ, eLpNorm (fun y : Fin 3 → ℝ => f (j.insertNth (α := fun _ => ℝ) t y)) 6
      volume ≠ ⊤ := fun t => by
    have h1 : ∀ y : Fin 3 → ℝ, ‖f (j.insertNth (α := fun _ => ℝ) t y)‖ₑ ≤
        ‖(Metric.closedBall (0 : Fin 3 → ℝ) (r + L)).indicator (fun _ => b) y‖ₑ := fun y => by
      by_cases hy : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) (r + L)
      · rw [indicator_of_mem hy, enorm_eq_self]
        have h3 : ∀ s, ‖β (j.insertNth (α := fun _ => ℝ) t y + c s)‖ₑ ≤ ‖b‖ₑ := fun s => by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hb _).trans (Real.le_norm_self b))
        refine (lintegral_mono fun s => h3 s).trans ?_
        rw [lintegral_const, Measure.restrict_apply_univ]
        refine mul_le_of_le_one_right' ((measure_mono hT1).trans ?_)
        simp
      · have h3 : ∀ s ∈ T, ‖β (j.insertNth (α := fun _ => ℝ) t y + c s)‖ₑ = 0 := fun s hs => by
          rw [enorm_eq_zero]
          refine image_eq_zero_of_notMem_tsupport fun h => hy ?_
          have h4 := hr h
          rw [mem_closedBall_zero_iff] at h4 ⊢
          have h5 : ‖y‖ ≤ ‖j.insertNth (α := fun _ => ℝ) t y‖ := by
            refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
            simpa using norm_le_pi_norm (j.insertNth (α := fun _ => ℝ) t y) (j.succAbove k)
          have h6 := norm_sub_le (j.insertNth (α := fun _ => ℝ) t y + c s) (c s)
          rw [add_sub_cancel_right] at h6
          linarith [hL s (hT1 hs)]
        rw [enorm_eq_self, hf]
        refine (setLIntegral_congr_fun hT h3).le.trans ?_
        simp
    refine ((eLpNorm_mono_enorm h1).trans_lt ?_).ne
    refine (eLpNorm_indicator_const_le _ _).trans_lt (ENNReal.mul_lt_top enorm_lt_top ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  have hkey : ∀ t : ℝ, |t| ≤ R → eLpNorm
      (fun y : Fin 3 → ℝ => f (j.insertNth (α := fun _ => ℝ) t y)) 6 volume ≤ K * D := by
    intro t ht
    have hU' : Measurable fun z : ℝ × (Fin 3 → ℝ) =>
        ‖β (j.insertNth (α := fun _ => ℝ) t z.2 + c z.1)‖ₑ := by
      simp only [insertNth_eq]
      have hcc := hc.continuous
      exact (hβ.continuous.comp (by fun_prop)).enorm.measurable
    refine (eLpNorm_lintegral_le_lintegral (μ := volume.restrict T) hU' (hfin t)).trans ?_
    simp only [eLpNorm_slice_add β hβ.continuous]
    refine (lintegral_mono fun s => eLpNorm_slice_le hβ hβc j (t + c s j)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, hK, mul_assoc, ← hnD]
    refine mul_le_mul_right ?_ _
    have hg : Differentiable ℝ fun s => t + c s j :=
      (differentiable_const t).add fun s =>
        (differentiableAt_pi.1 (hc.differentiable (by simp) s)) j
    refine lintegral_comp_le hg hT hδ (fun s hs => ?_) (fun s hs s' hs' h => hinj hs hs' ?_)
      (fun s hs => ?_) hnm
    · rw [deriv_const_add]
      exact hd s hs
    · exact add_left_cancel h
    · refine (abs_add_le _ _).trans (add_le_add (ht.trans (le_abs_self R)) ?_)
      exact (norm_le_pi_norm (c s) j).trans (hL s (hT1 hs))
  have hA : MeasurableSet {p : Fin 4 → ℝ | |p j| ≤ R} :=
    (isClosed_le ((continuous_apply j).abs) continuous_const).measurableSet
  have h6 : ∀ {X : Type} [MeasurableSpace X] {μ : Measure X} (g : X → ℝ≥0∞),
      eLpNorm g 6 μ = (∫⁻ x, g x ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) := fun g => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp
  have h7 : ∫⁻ p in {p : Fin 4 → ℝ | |p j| ≤ R}, f p ^ (6 : ℝ) ≤
      ENNReal.ofReal (2 * |R|) * (K * D) ^ (6 : ℝ) := by
    rw [← lintegral_indicator hA, lintegral_slice ((hfm.pow_const _).indicator hA) j]
    have h8 : ∀ t : ℝ, ∫⁻ y : Fin 3 → ℝ, {p : Fin 4 → ℝ | |p j| ≤ R}.indicator
        (fun p => f p ^ (6 : ℝ)) (j.insertNth (α := fun _ => ℝ) t y) ≤
          (Icc (-R) R).indicator (fun _ => (K * D) ^ (6 : ℝ)) t := fun t => by
      by_cases ht : |t| ≤ R
      · have ht' : t ∈ Icc (-R) R := abs_le.1 ht
        rw [indicator_of_mem ht']
        have h9 := ENNReal.rpow_le_rpow (hkey t ht) (z := 6) (by norm_num)
        rw [h6, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at h9
        refine le_trans (lintegral_mono fun y => ?_) h9
        rw [indicator_of_mem (by simpa using ht)]
      · refine le_trans (le_of_eq ?_) zero_le
        rw [← lintegral_zero (μ := (volume : Measure (Fin 3 → ℝ)))]
        exact lintegral_congr fun y => indicator_of_notMem (by simpa using ht) _
    refine (lintegral_mono h8).trans ?_
    rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, mul_comm]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    linarith [le_abs_self R]
  rw [h6]
  refine (ENNReal.rpow_le_rpow h7 (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

/-- **Averages over the translates of an immersed path** belong to `L⁶`. -/
theorem exists_eLpNorm_path_le [FiniteDimensional ℝ V] (hc : ContDiff ℝ 1 c)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, deriv c s ≠ 0) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ β : (Fin 4 → ℝ) → V, ContDiff ℝ 1 β → HasCompactSupport β →
      eLpNorm (fun p => ∫⁻ s in Icc (0 : ℝ) 1, ‖β (p + c s)‖ₑ) 6
        (volume.restrict (Metric.closedBall 0 R)) ≤ C * eLpNorm (fderiv ℝ β) 2 volume := by
  have hm : ∀ (T : Set ℝ) {β : (Fin 4 → ℝ) → V}, ContDiff ℝ 1 β →
      Measurable fun p => ∫⁻ s in T, ‖β (p + c s)‖ₑ := fun T β hβ => by
    have hU : Measurable fun z : ℝ × (Fin 4 → ℝ) => ‖β (z.2 + c z.1)‖ₑ :=
      (hβ.continuous.comp (continuous_snd.add (hc.continuous.comp continuous_fst))).enorm.measurable
    exact hU.lintegral_prod_left'
  refine isCompact_Icc.induction_on (p := fun T => ∃ C : ℝ≥0, ∀ β : (Fin 4 → ℝ) → V,
    ContDiff ℝ 1 β → HasCompactSupport β → eLpNorm (fun p => ∫⁻ s in T, ‖β (p + c s)‖ₑ) 6
      (volume.restrict (Metric.closedBall 0 R)) ≤ C * eLpNorm (fderiv ℝ β) 2 volume) ?_ ?_ ?_ ?_
  · exact ⟨0, fun β _ _ => by simp⟩
  · rintro T T' hTT' ⟨C, hC⟩
    exact ⟨C, fun β hβ hβc => (eLpNorm_mono_enorm fun p => by
      simpa using lintegral_mono_set hTT').trans (hC β hβ hβc)⟩
  · rintro T T' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun β hβ hβc => ?_⟩
    refine (eLpNorm_mono_enorm (g := (fun p => ∫⁻ s in T, ‖β (p + c s)‖ₑ) +
      fun p => ∫⁻ s in T', ‖β (p + c s)‖ₑ) fun p => by
        simpa using lintegral_union_le _ T T').trans ?_
    refine (eLpNorm_add_le (hm T hβ).aestronglyMeasurable (hm T' hβ).aestronglyMeasurable
      (by norm_num)).trans ?_
    rw [ENNReal.coe_add, add_mul]
    exact add_le_add (hC β hβ hβc) (hC' β hβ hβc)
  · intro s₀ hs₀
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h0 s₀ hs₀)
    have hd : Differentiable ℝ c := hc.differentiable (by simp)
    have hcj : ContDiff ℝ 1 fun s => c s j := (contDiff_apply ℝ ℝ j).comp hc
    have hdj : ∀ s, deriv (fun s => c s j) s = deriv c s j := fun s =>
      (hasDerivAt_pi.1 (hd s).hasDerivAt j).deriv
    have hcont : Continuous (deriv fun s => c s j) := hcj.continuous_deriv le_rfl
    have hne : deriv (fun s => c s j) s₀ ≠ 0 := by
      rw [hdj]
      exact hj
    set δ := |deriv (fun s => c s j) s₀| / 2 with hδ
    have hδ0 : 0 < δ := half_pos (abs_pos.2 hne)
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt δ hδ0
    set T := Icc (0 : ℝ) 1 ∩ Metric.ball s₀ ε with hT
    have hnear : ∀ s ∈ T, |deriv (fun s => c s j) s - deriv (fun s => c s j) s₀| < δ := fun s hs =>
      hball hs.2
    have hTm : MeasurableSet T := measurableSet_Icc.inter measurableSet_ball
    have hTc : Convex ℝ T := (convex_Icc 0 1).inter (convex_ball s₀ ε)
    have hinj : InjOn (fun s => c s j) T := by
      rcases lt_or_gt_of_ne hne with h | h
      · refine (strictAntiOn_of_deriv_neg hTc hcj.continuous.continuousOn fun s hs => ?_).injOn
        have h1 := abs_lt.1 (hnear s (interior_subset hs))
        rw [hδ, abs_of_neg h] at h1
        linarith [h1.2]
      · refine (strictMonoOn_of_deriv_pos hTc hcj.continuous.continuousOn fun s hs => ?_).injOn
        have h1 := abs_lt.1 (hnear s (interior_subset hs))
        rw [hδ, abs_of_pos h] at h1
        linarith [h1.1]
    obtain ⟨C, hC⟩ := exists_eLpNorm_piece_le (V := V) hc hTm inter_subset_left hδ0 (fun s hs => by
      have h1 := abs_sub_abs_le_abs_sub (deriv (fun s => c s j) s₀) (deriv (fun s => c s j) s)
      rw [abs_sub_comm] at h1
      linarith [hnear s hs]) hinj R
    refine ⟨T, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds s₀ hε), C, fun β hβ hβc =>
      (eLpNorm_mono_measure _ (Measure.restrict_mono (fun p hp => ?_) le_rfl)).trans (hC β hβ hβc)⟩
    exact (norm_le_pi_norm p j).trans (mem_closedBall_zero_iff.1 hp)

/-- **Averages over the translates of an immersed path**, for a function that is cut off. -/
theorem exists_eLpNorm_path_cut_le [FiniteDimensional ℝ V] (hc : ContDiff ℝ 1 c)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, deriv c s ≠ 0) (R : ℝ) {χ : (Fin 4 → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) : ∃ C : ℝ≥0, ∀ (f : (Fin 4 → ℝ) → V) (w : (Fin 4 → ℝ) → ℝ≥0∞),
      ContDiff ℝ 1 f → (∀ z ∈ tsupport χ, ‖f z‖ₑ ≤ w z) →
      (∀ z ∈ tsupport χ, ∃ D : (Fin 4 → ℝ) →L[ℝ] V, HasFDerivAt f D z ∧
        ∀ i, ‖D (Pi.single i 1)‖ₑ ≤ w z) →
      eLpNorm (fun p => ∫⁻ s in Icc (0 : ℝ) 1, ‖χ (p + c s) • f (p + c s)‖ₑ) 6
        (volume.restrict (Metric.closedBall 0 R)) ≤
          C * eLpNorm w 2 (volume.restrict (tsupport χ)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_path_le (V := V) hc h0 R
  obtain ⟨b, hb⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨b', hb'⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv ℝ)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hb0' : 0 ≤ b' := (norm_nonneg _).trans (hb' 0)
  refine ⟨C * (4 * b.toNNReal + b'.toNNReal), fun f w hf hw hD => ?_⟩
  refine (hC (fun z => χ z • f z) (hχ.smul hf) hχc.smul_right).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  have h1 : ∀ z, ‖fderiv ℝ (fun z => χ z • f z) z‖ₑ ≤ (4 * b.toNNReal + b'.toNNReal : ℝ≥0) *
      ‖(tsupport χ).indicator w z‖ₑ := fun z => by
    by_cases hz : z ∈ tsupport χ
    · obtain ⟨D, hDz, hDi⟩ := hD z hz
      have h3 : fderiv ℝ (fun z => χ z • f z) z = χ z • D + (fderiv ℝ χ z).smulRight (f z) :=
        ((hχ.differentiable (by simp) z).hasFDerivAt.smul hDz).fderiv
      rw [h3, indicator_of_mem hz, enorm_eq_self]
      have hDn : ‖D‖ₑ ≤ 4 * w z := by
        have h2 : ‖D‖ ≤ ∑ i, ‖D (Pi.single i 1)‖ := by
          refine D.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
          conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal h2).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        simp only [ofReal_norm]
        exact (Finset.sum_le_sum fun i _ => hDi i).trans_eq (by simp)
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ENNReal.coe_add, add_mul]
      refine add_le_add ?_ ?_
      · rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm D, ENNReal.coe_mul,
          mul_comm ((4 : ℝ≥0) : ℝ≥0∞), mul_assoc]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hb z)) hDn
      · rw [ContinuousLinearMap.norm_smulRight_apply, ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm (f z)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hb' z)) (hw z hz)
    · have h2 : fderiv ℝ (fun z => χ z • f z) z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz (tsupport_smul_subset_left χ f (tsupport_fderiv_subset ℝ h))
      rw [h2, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ h1) 2).trans_eq ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport χ).measurableSet, ENNReal.smul_def,
    smul_eq_mul]

end FurtherProofs.PropertyP
