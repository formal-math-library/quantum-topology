/-
Thin subsets of the cylinder over a Riemannian manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic

/-!
# Thin subsets of cylinders

Let `S` be a thin subset of a Riemannian manifold `N`.  The lines `ℝ × S` in the cylinder `ℝ × N`
have infinite length, so a function that vanishes near them need not have finite energy.  But their
bounded closed parts are thin.

## Main result

* `Supplements.isThin_cylinder`: **bounded closed parts of the lines are thin**.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace Supplements

open FurtherProofs FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SecondCountableTopology N] {n : ℕ}
  {T : InstantonKnot.MetricFrame I N n} {S : Set N} {A : Set (ℝ × N)}

/-- **Bounded closed parts of the lines over a thin set** are thin in the cylinder. -/
theorem isThin_cylinder (hS : IsThin T S) (hA : IsClosed A) (hAS : ∀ p ∈ A, p.2 ∈ S) {r : ℝ}
    (hr : ∀ p ∈ A, |p.1| ≤ r) : IsThin T.cylinder A where
  isClosed := hA
  exists_bound := by
    obtain ⟨C, hC⟩ := hS.exists_bound
    let χ : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
    have hχ : ContDiff ℝ ∞ χ := χ.contDiff
    set B : Set ℝ := tsupport χ
    have hBc : IsCompact B := χ.hasCompactSupport
    set m : ℝ≥0 := (volume B).toNNReal
    have hm : volume B = m := (ENNReal.coe_toNNReal hBc.measure_lt_top.ne).symm
    obtain ⟨K, hK⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
      χ.hasCompactSupport.deriv
    refine ⟨m * C + ‖K‖₊ ^ 2 * m, fun ε hε => ?_⟩
    obtain ⟨η, h1, h2, h3, h4, h5⟩ := hC (min 1 (ε / (m + 1)))
      (lt_min one_pos (ENNReal.div_pos hε.ne' (by simp)))
    set D := tsupport fun x => 1 - η x
    have hη : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × N => 1 - χ p.1 * (1 - η p.2) :=
      contMDiff_const.sub ((hχ.contMDiff.comp contMDiff_fst).mul
        (contMDiff_const.sub (h1.comp contMDiff_snd)))
    have hd (p : ℝ × N) := (hη.contMDiffAt (x := p)).mdifferentiableAt (by simp)
    refine ⟨fun p => 1 - χ p.1 * (1 - η p.2), hη, fun p => ?_, ?_, ?_, fun i => ?_⟩
    · have h6 := χ.nonneg (x := p.1)
      have h7 := χ.le_one (x := p.1)
      have h8 := sub_nonneg.2 (h2 p.2).2
      exact ⟨sub_nonneg.2 (mul_le_one₀ h7 h8 (sub_le_self _ (h2 p.2).1)),
        sub_le_self _ (mul_nonneg h6 h8)⟩
    · refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
      have h6 : p.1 ∈ Metric.ball (0 : ℝ) χ.rIn := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs]
        exact (hr p hp).trans_lt ((le_abs_self r).trans_lt (lt_add_one _))
      filter_upwards [continuous_fst.continuousAt.eventually (χ.eventuallyEq_one_of_mem_ball h6),
        continuous_snd.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 h3 _ (hAS p hp))]
        with q hq hq'
      rw [hq, hq', Pi.one_apply, sub_zero, one_mul, sub_self]
    · have h6 : tsupport (fun p : ℝ × N => 1 - (1 - χ p.1 * (1 - η p.2))) ⊆ B ×ˢ D := by
        refine closure_minimal (fun p hp => ⟨subset_tsupport _ fun h6 => hp ?_,
          subset_tsupport _ fun h6 => hp ?_⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _))
        · simp [h6]
        · simp [show 1 - η p.2 = 0 from h6]
      refine (measure_mono h6).trans ?_
      rw [T.volume_cylinder, Measure.prod_prod, hm]
      exact (mul_le_mul' le_self_add (h4.trans (min_le_right _ _))).trans ENNReal.mul_div_le
    · have hBm : MeasurableSet B := (isClosed_tsupport _).measurableSet
      have hDm : MeasurableSet D := (isClosed_tsupport _).measurableSet
      rw [T.volume_cylinder]
      refine Fin.cases ?_ (fun i => ?_) i
      · have h6 (t : ℝ) : ‖deriv χ t‖ₑ ^ 2 ≤ B.indicator (fun _ => (‖K‖₊ ^ 2 : ℝ≥0∞)) t := by
          by_cases ht : t ∈ B
          · rw [indicator_of_mem ht]
            gcongr
            exact enorm_le_iff_norm_le.2 ((hK t).trans (le_abs_self K))
          · simp [Function.notMem_support.1 fun h => ht (support_deriv_subset h)]
        have h7 (x : N) : ‖1 - η x‖ₑ ^ 2 ≤ D.indicator 1 x := by
          by_cases hx : x ∈ D
          · rw [indicator_of_mem hx, Pi.one_apply, ← ofReal_norm,
              Real.norm_of_nonneg (sub_nonneg.2 (h2 x).2)]
            exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 (sub_le_self _ (h2 x).1))
          · simp [image_eq_zero_of_notMem_tsupport hx]
        refine (lintegral_mono (g := fun p => B.indicator (fun _ => (‖K‖₊ ^ 2 : ℝ≥0∞)) p.1 *
          D.indicator 1 p.2) fun p => ?_).trans ?_
        · have h8 : frameDeriv T.cylinder.frame 0 (fun p => 1 - χ p.1 * (1 - η p.2)) p =
              -(deriv χ p.1 * (1 - η p.2)) :=
            (frameDeriv_cylinderFrame_zero (hd p)).trans (((hχ.differentiable (by simp)
              p.1).hasDerivAt.mul_const (1 - η p.2)).const_sub 1).deriv
          rw [h8, enorm_neg, enorm_mul, mul_pow]
          exact mul_le_mul' (h6 _) (h7 _)
        · rw [lintegral_prod_mul (aemeasurable_const.indicator hBm)
            (measurable_one.indicator hDm).aemeasurable, lintegral_indicator_const hBm,
            lintegral_indicator_one hDm, hm]
          push_cast
          exact (mul_le_of_le_one_right' (h4.trans (min_le_left _ _))).trans le_add_self
      · have h6 (p : ℝ × N) : frameDeriv T.cylinder.frame i.succ
            (fun p => 1 - χ p.1 * (1 - η p.2)) p = χ p.1 * frameDeriv T.frame i η p.2 := by
          refine (frameDeriv_cylinderFrame_succ (hd p) i).trans ?_
          have h7 : HasDerivAt (fun s => 1 - χ p.1 * (1 - s)) (χ p.1) (η p.2) := by
            simpa using ((((hasDerivAt_id (η p.2)).const_sub 1).const_mul (χ p.1)).const_sub 1)
          have h8 := (h7.hasFDerivAt.hasMFDerivAt.comp p.2
            (h1.mdifferentiableAt (x := p.2) (by simp)).hasMFDerivAt).mfderiv
          exact (DFunLike.congr_fun h8 (T.frame i p.2)).trans
            (mul_comm (frameDeriv T.frame i η p.2) (χ p.1))
        have h7 (t : ℝ) : ‖χ t‖ₑ ^ 2 ≤ B.indicator 1 t := by
          by_cases ht : t ∈ B
          · rw [indicator_of_mem ht, Pi.one_apply, ← ofReal_norm, Real.norm_of_nonneg χ.nonneg]
            exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 χ.le_one)
          · simp [image_eq_zero_of_notMem_tsupport ht]
        have h8 : StronglyMeasurable (frameDeriv T.frame i η) :=
          funext (MetricBundle.deriv_trivial (T := T) i η) ▸
            (MetricBundle.isSmooth_trivial.2 h1).stronglyMeasurable_deriv i
        refine (lintegral_mono (g := fun p => B.indicator 1 p.1 * ‖frameDeriv T.frame i η p.2‖ₑ ^ 2)
          fun p => ?_).trans ?_
        · rw [h6, enorm_mul, mul_pow]
          exact mul_le_mul_left (h7 _) _
        · rw [lintegral_prod_mul (measurable_one.indicator hBm).aemeasurable
            (h8.measurable.enorm.pow_const 2).aemeasurable, lintegral_indicator_one hBm, hm]
          push_cast
          exact (mul_le_mul_right (h5 i) _).trans le_self_add

end Supplements
