/-
Bounds of sections of a cylinder in charts over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DecayingOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.ReadingPath
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Family

/-!
# Bounds in charts over orbifolds

A path of smooth sections over a closed orbifold is smooth in the charts, with derivatives bounded
by multiples of a weight of the time, exactly when it is a smooth section over the cylinder whose
covariant derivatives are bounded so.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isReadingPath_iff`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] [T2Space N]
  {n : ℕ} {T : MetricFrame I N n} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : ℝ → ℝ} {p : ℝ → SmoothSection F}

/-- Covariant derivatives over the part of a chart which carries the norm. -/
private theorem exists_orderSize_le (hw : ∀ t, 0 ≤ w t)
    (hs : F.cylinder.IsSmooth fun q : ℝ × N => p q.1 q.2) (h : IsReadingPath F.readings w p) (m : ℕ)
    (c : T.chartIndex) : ∃ C : ℝ≥0, ∀ t, ∀ v ∈ T.windowCore c,
      F.cylinder.orderSize m (fun q : ℝ × N => p q.1 q.2) (t, proj v) ≤
        C * ENNReal.ofReal (w t) := by
  set φ := chart I (c : N)
  set f : ℝ × E → V := fun z => F.readings.read c (p z.1) z.2
  have hd : {0} ×ˢ T.coreImage c ⊆ T.cover.cylinder.chartDomain (T.cover.index (lift (c : N)))
      ((0 : ℝ), lift (c : N)) := fun q hq => by
    show q ∈ (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), (lift (c : N) : Cover I N))).target ∩
      (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), (lift (c : N) : Cover I N))).symm ⁻¹'
        (Prod.snd ⁻¹' T.cover.source (T.cover.index (lift (c : N))))
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    have h1 := T.coreImage_subset c hq.2
    exact ⟨⟨mem_univ _, h1.1⟩, T.window_subset_gauge c h1.2⟩
  obtain ⟨A, hA⟩ := F.cover.cylinder.exists_orderSize_le_of_iteratedFDeriv hd
    (isCompact_singleton.prod (T.isCompact_coreImage c)) m
  obtain ⟨C, hC, hb⟩ := ((h c).2 _ (T.isCompact_coreImage c) (T.coreImage_subset c) m).exists_le
    fun z _ => hw z.1
  refine ⟨A * C.toNNReal, fun t v hv => ?_⟩
  have hy : φ v ∈ T.coreImage c := mem_image_of_mem _ hv
  have hs' : F.cover.cylinder.IsSmooth fun q : ℝ × Cover I N => p q.1 (proj q.2) := hs
  have h3 : (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), (lift (c : N) : Cover I N))).symm (0, φ v) =
      (0, v) := by
    rw [extChartAt_prod]
    exact Prod.ext rfl (φ.left_inv (T.window_subset_source c hv.1))
  have h4 := hA _ (hs'.comp_add t) (0, φ v) ⟨rfl, hy⟩ (C.toNNReal * ENNReal.ofReal (w t))
    fun i hi => ?_
  · rw [h3, InstantonKnot.MetricBundle.orderSize_comp_add hs', zero_add, ← mul_assoc] at h4
    rw [ENNReal.coe_mul]
    exact (hs.orderSize_proj m (t, v)).trans_le h4
  · have h5 : F.cover.cylinder.read (T.cover.index (lift (c : N)))
        (fun q : ℝ × Cover I N => p (q.1 + t) (proj q.2)) ∘
          (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), (lift (c : N) : Cover I N))).symm =
            fun q => f (q.1 + t, q.2) := by
      rw [extChartAt_prod]
      rfl
    have h7 : (fun q : ℝ × E => f (q.1 + t, q.2)) = fun q => f (q + (t, 0)) :=
      funext fun q => congrArg (fun y => f (q.1 + t, y)) (add_zero q.2).symm
    rw [h5, h7, iteratedFDeriv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero]
    have h6 := hb i hi (t, φ v) ⟨mem_univ _, hy⟩
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hC,
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h6

/-- **Bounds in charts** are bounds of the covariant derivatives. -/
theorem isReadingPath_iff (hw : ∀ t, 0 ≤ w t) :
    IsReadingPath F.readings w p ↔ F.cylinder.IsSmooth (fun q : ℝ × N => p q.1 q.2) ∧
      ∀ m, ∃ C : ℝ≥0, ∀ q, F.cylinder.orderSize m (fun q : ℝ × N => p q.1 q.2) q ≤
        C * ENNReal.ofReal (w q.1) := by
  have hf : F.cylinder.IsSmooth (fun q : ℝ × N => p q.1 q.2) ↔
      F.IsSmoothFamily univ fun t => p t := by
    refine forall_congr' fun k => ?_
    rw [univ_prod]
    rfl
  refine ⟨fun h => ?_, fun h c => ?_⟩
  · have hs := hf.2 (isSmoothFamily_iff.2 fun c => (h c).1)
    refine ⟨hs, fun m => ?_⟩
    choose C hC using exists_orderSize_le hw hs h m
    refine ⟨∑ c, C c, fun q => ?_⟩
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ T.chartIndex, T.weight c q.2 ≠ 0 := by
      by_contra! h0
      have h1 := T.sum_weight q.2
      rw [Finset.sum_eq_zero h0] at h1
      exact zero_ne_one h1
    have h1 := subset_tsupport _ hcx
    obtain ⟨v, hv, hvq⟩ := T.tsupport_weight_subset c h1
    have h2 := hC ⟨c, hc⟩ q.1 v ⟨hv, by rwa [mem_preimage, hvq]⟩
    rw [hvq] at h2
    exact h2.trans (mul_le_mul_left (ENNReal.coe_le_coe.2
      (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ ⟨c, hc⟩))) _)
  · exact InstantonKnot.MetricBundle.isWeightedOn_read_comp (F := F.cover)
      (u := fun q => p q.1 (proj q.2)) hw h.1
      (fun m => (h.2 m).imp fun C hC q => (h.1.orderSize_proj m q).ge.trans (hC _))
      (T.isOpen_windowImage c) ((contMDiffOn_extChartAt_symm _).mono inter_subset_left)
      fun y hy => T.window_subset_gauge c hy.2

end FurtherProofs.Orbifold.MetricBundle
