/-
A Banach space of self-dual forms as sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Universal

/-!
# Self-dual forms as sections of class `L²_1`

Self-dual forms which depend continuously on a parameter, with support in a compact set, depend
continuously on it as sections of class `L²_1`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.IsFormFamily.exists_isJet`.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {K : Set M}

/-- The norm of a bounded function on a compact set. -/
private theorem enorm_le_of_forall {V : Type*} [NormedAddCommGroup V] (hK : MeasurableSet K)
    {f : Lp V 2 T.volume} {g : M → V} (hf : f =ᵐ[T.volume] g) {B : ℝ≥0∞} (h0 : ∀ x ∉ K, g x = 0)
    (hB : ∀ x, ‖g x‖ₑ ≤ B) : ‖f‖ₑ ≤ B * T.volume K ^ (2⁻¹ : ℝ) := by
  rw [Lp.enorm_def, eLpNorm_congr_ae hf]
  have h1 : ∀ᵐ x ∂T.volume, ‖g x‖ₑ ≤ ‖K.indicator (fun _ => B) x‖ₑ := ae_of_all _ fun x => by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hB x
    · simp [h0 x hx]
  refine (eLpNorm_mono_enorm_ae h1).trans ?_
  rw [eLpNorm_indicator_const hK two_ne_zero ENNReal.ofNat_ne_top]
  simp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {η : W →ₗ[ℝ] M → PairSpace}

/-- **A space of self-dual forms** as sections of class `L²_1`. -/
theorem IsFormFamily.exists_isJet [BoundarylessManifold I M] [T2Space M]
    (h : S.IsFormFamily K η) :
    ∃ A : W →L[ℝ] S.targets.jets, ∀ w, S.targets.IsJet (A w).1 (η w) := by
  choose A hA using fun w => (h.isForm w).isSmooth.exists_isJet (h.isForm w).hasCompactSupport
  obtain ⟨C, hC⟩ := h.exists_orderSize_le 1
  have h1 (w) {x} (hx : x ∉ K) : S.targets.orderSize 1 (η w) x = 0 :=
    MetricBundle.orderSize_eq_zero_of_notMem_tsupport 1 fun hx' => hx (closure_minimal
      (support_subset_iff'.2 fun y hy => h.eq_zero w hy) h.isCompact.isClosed hx')
  simp only [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero, add_eq_zero,
    enorm_eq_zero] at hC h1
  have hK : T.volume K ^ (2⁻¹ : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) h.isCompact.measure_lt_top.ne
  have h2 (w : W) {B : ℝ≥0∞} (hB : B ≤ C * ‖w‖ₑ * T.volume K ^ (2⁻¹ : ℝ)) :
      B.toReal ≤ C * (T.volume K ^ (2⁻¹ : ℝ)).toReal * ‖w‖ := by
    refine (ENNReal.toReal_mono (by finiteness) hB).trans_eq ?_
    simp [mul_right_comm]
  refine ⟨LinearMap.mkContinuous ⟨⟨A, fun w w' => Subtype.ext ((hA _).eq ?_)⟩, fun c w =>
    Subtype.ext ((hA _).eq ?_)⟩ (2 * (C * (T.volume K ^ (2⁻¹ : ℝ)).toReal)) fun w => ?_, hA⟩
  · rw [map_add]
    exact (hA w).add (hA w')
  · rw [map_smul]
    exact (hA w).smul c
  · have h3 := h2 w (enorm_le_of_forall h.isCompact.measurableSet (hA w).fst_ae_eq
      (fun x hx => (h1 w hx).1) fun x => le_self_add.trans (hC w x))
    have h4 := h2 w (enorm_le_of_forall h.isCompact.measurableSet (hA w).snd_ae_eq
      (fun x hx => (h1 w hx).2) fun x => le_add_self.trans (hC w x))
    rw [toReal_enorm] at h3 h4
    refine (norm_le_norm_fst_add_norm_snd (A w).1).trans ((add_le_add h3 h4).trans_eq ?_)
    ring

end FurtherProofs.MonopoleKnot.SpincBundle
