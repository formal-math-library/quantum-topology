/-
Differences of sections on a half of a long neck, cut off in the neck, are small.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Exponential
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.SmallJets

/-!
# Cut differences

On one half of manifolds with longer and longer necks let sections tend to a limit on compact sets.
If, up to a time beyond the middle of the neck, the differences from the limit and their derivatives
decay exponentially, with the same bounds for all sections, then the differences, cut off in the
neck, tend to zero in `L²_2`.

## Main result

* `FurtherProofs.InstantonKnot.IsEndSystem.eventually_exists_isSecondJet_cut`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {s : M → ℝ} {p : ℝ → ℝ} {c D D' b : ℝ}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {F : MetricBundle T V} {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- **Differences which are cut off in longer and longer necks** tend to zero in `L²_2`, if they
decay exponentially up to the place where they are cut off. -/
theorem IsEndSystem.eventually_exists_isSecondJet_cut (h : IsEndSystem τ Φ) (hs : T.IsNeckTime s)
    (hc : T.HasHessianBound s c) (hp : ContDiff ℝ ∞ p) (hp1 : ∀ t, |p t| ≤ 1)
    (hD : ∀ t, |deriv p t| ≤ D) (hD' : ∀ t, |deriv (deriv p) t| ≤ D') (hb : ∀ t ≥ b, p t = 0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {w : ℕ → M → V} {a : M → V}
    (hw : ∀ i, F.IsSmooth (w i)) (ha : F.IsSmooth a) (hwa : F.ConvergesSmoothly univ w a)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ᶠ i in atTop, ∀ y, s y ≤ (1 + b) * r i →
      F.orderSize 2 (fun y => w i y - a y) y ≤ ENNReal.ofReal (C * Real.exp (-δ * τ y)))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in atTop, ∃ J : F.secondJets,
      F.IsSecondJet J.1 (fun y => p (s y / r i - 1) • (w i y - a y)) ∧ ‖J‖ ≤ η := by
  obtain ⟨A, hA⟩ := hs.exists_orderSize_smul_le (F' := F) hc hp hp1 hD hD'
  have hwas (i : ℕ) : F.IsSmooth fun y => w i y - a y := (hw i).sub ha
  have hps (i : ℕ) : ContMDiff I 𝓘(ℝ) ∞ fun y => p (s y / r i - 1) :=
    (hp.comp ((contDiff_id.div_const (r i)).sub contDiff_const)).comp_contMDiff hs.contMDiff
  have hc : Continuous fun y => Real.exp (-δ * τ y) :=
    Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)
  have h1 : MemLp (fun y => Real.exp (-δ * τ y)) 2 T.volume := by
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
      ((h.integrable_exp (mul_pos two_pos hδ)).congr (.of_forall fun y => ?_))
    simp only [sq, ← Real.exp_add]
    ring_nf
  refine MetricBundle.eventually_exists_isSecondJet h.isSecondExhaustion
    (fun i => (hwas i).smul (hps i)) (h1.const_mul (A * C)) ?_ (fun y => ?_) hη
  · filter_upwards [hC, hr.eventually_ge_atTop 1] with i hi hri y
    rcases le_or_gt (s y) ((1 + b) * r i) with hy | hy
    · refine (hA _ hri _ (hwas i) y).trans ((mul_le_mul' le_rfl (hi y hy)).trans_eq ?_)
      rw [mul_assoc, ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    · have h2 : (fun y => p (s y / r i - 1) • (w i y - a y)) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const hs.contMDiff.continuous).mem_nhds hy] with z hz
        have h3 : b ≤ s z / r i - 1 := by
          rw [le_sub_iff_add_le', le_div_iff₀ (one_pos.trans_le hri)]
          exact le_of_lt hz
        rw [hb _ h3, zero_smul, Pi.zero_apply]
      rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport 2
        (notMem_tsupport_iff_eventuallyEq.2 h2)]
      exact zero_le
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hA0 : ε / (A + 1) ≠ 0 := (ENNReal.div_pos hε.ne' (by finiteness)).ne'
    filter_upwards [hwa 2 {y} (subset_univ _) isCompact_singleton _ (pos_iff_ne_zero.2 hA0),
      hr.eventually_ge_atTop 1] with i hi hri
    refine (hA _ hri _ (hwas i) y).trans ((mul_le_mul' (b := ((A + 1 : ℝ≥0) : ℝ≥0∞)) ?_
      (hi y rfl)).trans ?_)
    · exact ENNReal.coe_le_coe.2 le_self_add
    · push_cast
      exact ENNReal.mul_div_le

end FurtherProofs.InstantonKnot
