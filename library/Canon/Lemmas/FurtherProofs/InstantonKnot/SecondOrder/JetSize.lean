/-
The norms of the sections of class `L²_1` and `L²_2` by the sizes of their derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets

/-!
# Norms and sizes of derivatives

For a smooth section the norms in the spaces of sections of class `L²_1` and `L²_2` and the norms in
square mean of the sizes of its derivatives bound each other.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsJet.eLpNorm_orderSize_le`,
  `FurtherProofs.InstantonKnot.MetricBundle.norm_le_of_eLpNorm_orderSize_le`: class `L²_1`.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJet.eLpNorm_orderSize_le`: class `L²_2`.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : M → V}

/-- The norm of a section of class `L²_1` is bounded by the sizes of its derivatives. -/
private theorem enorm_le_eLpNorm_orderSize {J : JetSpace T V} (hJ : F.IsJet J w) :
    ‖J‖ₑ ≤ 2 * eLpNorm (F.orderSize 1 w) 2 T.volume := by
  have h1 : ‖J.fst‖ₑ ≤ eLpNorm (F.orderSize 1 w) 2 T.volume := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hJ.fst_ae_eq]
    exact eLpNorm_mono_enorm fun x => F.enorm_le_orderSize 1 w x
  have h2 : ‖J.snd‖ₑ ≤ eLpNorm (F.orderSize 1 w) 2 T.volume := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hJ.snd_ae_eq]
    exact eLpNorm_mono_enorm fun x => by
      rw [enorm_eq_self, orderSize_succ, orderSize_zero]
      exact le_add_self
  rw [two_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_le_norm_fst_add_norm_snd J)

/-- One derivative more. -/
private theorem eLpNorm_orderSize_succ_le (hw : F.IsSmooth w) (m : ℕ) :
    eLpNorm (F.orderSize (m + 1) w) 2 T.volume ≤
      eLpNorm w 2 T.volume + eLpNorm (F.forms.orderSize m (F.gradient w)) 2 T.volume := by
  have h : F.orderSize (m + 1) w = F.orderSize 0 w + F.forms.orderSize m (F.gradient w) := rfl
  rw [h]
  exact (eLpNorm_add_le (measurable_orderSize 0 hw).aestronglyMeasurable
    (measurable_orderSize m (isSmooth_gradient hw)).aestronglyMeasurable one_le_two).trans_eq
      (congrArg (· + _) (eLpNorm_congr_enorm_ae (ae_of_all _ fun x => rfl)))

/-- The size of a section of class `L²_1` with its derivative. -/
theorem IsJet.eLpNorm_orderSize_le {J : JetSpace T V} (hJ : F.IsJet J w) :
    eLpNorm (F.orderSize 1 w) 2 T.volume ≤ 2 * ‖J‖ₑ := by
  refine (eLpNorm_orderSize_succ_le hJ.isSmooth 0).trans ?_
  have h : eLpNorm (F.forms.orderSize 0 (F.gradient w)) 2 T.volume = ‖J.snd‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hJ.snd_ae_eq]
    exact eLpNorm_congr_enorm_ae (ae_of_all _ fun x => rfl)
  rw [h, ← eLpNorm_congr_ae hJ.fst_ae_eq, ← Lp.enorm_def, two_mul]
  exact add_le_add (WithLp.enorm_fst_le _ J) (WithLp.enorm_snd_le _ J)

/-- The size of a section of class `L²_2` with its derivatives. -/
theorem IsSecondJet.eLpNorm_orderSize_le {J : SecondJetSpace T V} (hJ : F.IsSecondJet J w) :
    eLpNorm (F.orderSize 2 w) 2 T.volume ≤ 3 * ‖J‖ₑ := by
  refine (eLpNorm_orderSize_succ_le hJ.fst.isSmooth 1).trans ?_
  have h : (3 : ℝ≥0∞) = 1 + 2 := by norm_num
  rw [← eLpNorm_congr_ae hJ.fst.fst_ae_eq, ← Lp.enorm_def, h, add_mul, one_mul]
  exact add_le_add ((WithLp.enorm_fst_le _ J.fst).trans (WithLp.enorm_fst_le _ J))
    (hJ.snd.eLpNorm_orderSize_le.trans (mul_le_mul' le_rfl (WithLp.enorm_snd_le _ J)))

/-- Bounds for a norm of class `L²_1`. -/
theorem norm_le_of_eLpNorm_orderSize_le {J : F.jets} (hJ : F.IsJet J.1 w) {C : ℝ≥0} {r : ℝ}
    (hr : 0 ≤ r) (h : eLpNorm (F.orderSize 1 w) 2 T.volume ≤ C * ENNReal.ofReal r) :
    ‖J‖ ≤ 2 * C * r := by
  have h1 := (enorm_le_eLpNorm_orderSize hJ).trans (mul_le_mul' le_rfl h)
  have h2 : 2 * (C * ENNReal.ofReal r) = ENNReal.ofReal (2 * C * r) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, mul_assoc]
    simp
  rw [← ofReal_norm, h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- Bounds for a norm in square mean. -/
theorem norm_jetValue_le_of_eLpNorm_orderSize_le {J : F.jets} (hJ : F.IsJet J.1 w) {C : ℝ≥0}
    {r : ℝ} (hr : 0 ≤ r) (h : eLpNorm (F.orderSize 0 w) 2 T.volume ≤ C * ENNReal.ofReal r) :
    ‖F.jetValue J‖ ≤ C * r := by
  have h1 : ‖J.1.fst‖ₑ = eLpNorm (F.orderSize 0 w) 2 T.volume := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hJ.fst_ae_eq]
    exact eLpNorm_congr_enorm_ae (ae_of_all _ fun x => rfl)
  have h2 : C * ENNReal.ofReal r = ENNReal.ofReal (C * r) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    simp
  rw [← h1, ← ofReal_norm, h2] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- Bounds by a norm of class `L²_2`. -/
theorem le_norm_of_le_eLpNorm_orderSize {J : F.secondJets} (hJ : F.IsSecondJet J.1 w) {C : ℝ≥0}
    {r : ℝ} (h : ENNReal.ofReal r ≤ C * eLpNorm (F.orderSize 2 w) 2 T.volume) :
    r ≤ C * 3 * ‖J‖ := by
  have h1 := h.trans (mul_le_mul' le_rfl hJ.eLpNorm_orderSize_le)
  have h2 : C * (3 * ENNReal.ofReal ‖J.1‖) = ENNReal.ofReal (C * 3 * ‖J.1‖) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    simp
  rw [← ofReal_norm, h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

end FurtherProofs.InstantonKnot.MetricBundle
