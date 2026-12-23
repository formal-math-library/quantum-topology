/-
Integrals of functions on a slab along lines, in the space L⁶.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGain

/-!
# Integrals along parallel segments

The integrals of a smooth function on `ℝ × ℝ³` along the segments of a fixed length in the first
variable are a function on `ℝ³`.  By the inequalities of Minkowski and Sobolev it belongs to `L⁶` if
the derivative of the function is square integrable.

## Main result

* `FurtherProofs.InstantonKnot.exists_eLpNorm_six_segment_le`.
-/

open scoped ContDiff ENNReal NNReal Topology
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The integrals along parallel segments** belong to `L⁶`. -/
theorem exists_eLpNorm_six_segment_le (ℓ : ℝ) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) : ∃ K : ℝ≥0, ∀ h : ℝ × EuclideanSpace ℝ (Fin 3) → W, ContDiff ℝ 1 h →
      (∀ v, v.2 ∉ C → h v = 0) → eLpNorm (fun y => ∫⁻ s in Ico 0 ℓ, ‖h (s, y)‖ₑ) 6 volume ≤
        K * (∫⁻ v in Ico 0 ℓ ×ˢ C, ‖fderiv ℝ h v‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  set S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2
  refine ⟨(S * ENNReal.ofReal ℓ ^ (1 / 2 : ℝ)).toNNReal, fun h hh h0 => ?_⟩
  have hd (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ‖fderiv ℝ (fun y => h (s, y)) y‖ ≤
      ‖C.indicator (fun y => ‖fderiv ℝ h (s, y)‖) y‖ := by
    by_cases hy : y ∈ C
    · have h1 := ((hh.differentiable one_ne_zero (s, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right s y)).fderiv
      rw [indicator_of_mem hy, norm_norm]
      refine (congrArg norm h1).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ _)
    · have h1 : (fun y => h (s, y)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz
        exact h0 (s, z) hz
      rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have hm : Measurable fun v => ‖fderiv ℝ h v‖ₑ ^ (2 : ℝ) :=
    (hh.continuous_fderiv one_ne_zero).enorm.measurable.pow_const _
  let w (s : ℝ) : ℝ≥0∞ := eLpNorm (fun y => ‖fderiv ℝ h (s, y)‖) 2 (volume.restrict C)
  have h2 (s : ℝ) : w s = (∫⁻ y in C, ‖fderiv ℝ h (s, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simp only [w]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp
  have hw : Measurable w := by
    rw [funext h2]
    exact hm.lintegral_prod_right'.pow_const _
  have hs (s : ℝ) : eLpNorm (fun y => h (s, y)) 6 volume ≤ S * w s := by
    refine (eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (hh.comp (contDiff_prodMk_right s))
      (.intro hC fun y hy => h0 (s, y) hy) (p := 2) (p' := 6) (by norm_num) (by simp)
        (by simp; norm_num)).trans (mul_le_mul' le_rfl ((eLpNorm_mono (hd s)).trans_eq ?_))
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hC.measurableSet]
    rfl
  have hfin : eLpNorm (fun y => ∫⁻ s in Ico 0 ℓ, ‖h (s, y)‖ₑ) 6 volume ≠ ⊤ := by
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0) (b := ℓ)).prod hC).exists_bound_of_continuousOn
      hh.continuous.continuousOn
    have h1 (y : EuclideanSpace ℝ (Fin 3)) : ‖∫⁻ s in Ico 0 ℓ, ‖h (s, y)‖ₑ‖ₑ ≤
        ‖C.indicator (fun _ => (ENNReal.ofReal B * ENNReal.ofReal ℓ)) y‖ₑ := by
      by_cases hy : y ∈ C
      · rw [indicator_of_mem hy, enorm_eq_self, enorm_eq_self]
        refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal B) measurableSet_Ico
          fun s hs => ?_).trans_eq ?_
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hB (s, y) ⟨Ico_subset_Icc_self hs, hy⟩)
        · rw [setLIntegral_const, Real.volume_Ico, sub_zero]
      · simp [h0 (_, y) hy]
    refine ((eLpNorm_mono_enorm h1).trans_lt ?_).ne
    refine (eLpNorm_indicator_const_le _ _).trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · rw [enorm_eq_self]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.measure_lt_top.ne
  have hU : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin 3) => ‖h z‖ₑ :=
    hh.continuous.enorm.measurable
  calc eLpNorm (fun y => ∫⁻ s in Ico 0 ℓ, ‖h (s, y)‖ₑ) 6 volume
      ≤ ∫⁻ s in Ico 0 ℓ, eLpNorm (fun y => h (s, y)) 6 volume := by
        refine (PropertyP.eLpNorm_lintegral_le_lintegral hU hfin).trans_eq ?_
        simp only [eLpNorm_enorm]
    _ ≤ ∫⁻ s in Ico 0 ℓ, S * w s := lintegral_mono hs
    _ = S * ∫⁻ s in Icc 0 ℓ, w s := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, restrict_Ico_eq_restrict_Icc]
    _ ≤ S * (ENNReal.ofReal ℓ ^ (1 / 2 : ℝ) *
          (∫⁻ s in Icc 0 ℓ, w s ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact setLIntegral_Icc_le ℓ hw
    _ = _ := by
        rw [ENNReal.coe_toNNReal (by finiteness), mul_assoc, Measure.volume_eq_prod,
          ← Measure.prod_restrict, restrict_Ico_eq_restrict_Icc, lintegral_prod _ hm.aemeasurable]
        congr 4
        funext s
        rw [h2, ← ENNReal.rpow_mul]
        norm_num

end FurtherProofs.InstantonKnot
