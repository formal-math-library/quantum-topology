/-
Bounds for sums of sections over the fibres of the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Bounds for sums over the fibres

Let finitely many moves act on the open set `W`.  The sum over the fibres of a smooth section with
compact support in `W` is bounded in `L²_m` by the section.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.eLpNorm_le_of_le_sum`: Lebesgue norms.
* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.orderSize_le_sum`: covariant derivatives.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {W : Set (Cover I X)}
  {s : Finset (Move I X)}

/-- **Lebesgue norms**: a function on the orbifold which is bounded by the sums over the fibres. -/
theorem MetricFrame.eLpNorm_le_of_le_sum [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [BorelSpace X] (hW : IsUniformized W s) {g : X → ℝ≥0∞} {h : Cover I X → ℝ≥0∞}
    (hg : AEStronglyMeasurable g T.volume) (hh : AEStronglyMeasurable h T.cover.volume)
    (h0 : ∀ x ∉ proj '' W, g x = 0)
    (hgh : ∀ u ∈ W, u ∈ regular → g (proj u) ≤ ∑ m ∈ s, h (move m u)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm g p T.volume ≤ s.card * eLpNorm h p T.cover.volume := by
  have hr := measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular
  have hW' : (W : Set (Cover I X)) =ᵐ[T.cover.volume] (W ∩ regular : Set (Cover I X)) := by
    filter_upwards [hr] with u hu
    exact propext ⟨fun h => ⟨h, not_not.1 hu⟩, fun h => h.1⟩
  -- moves keep the volume
  have h1 (m : Move I X) (hm : m ∈ s) :
      AEStronglyMeasurable (fun u => h (move m u)) (T.cover.volume.restrict W) ∧
        eLpNorm (fun u => h (move m u)) p (T.cover.volume.restrict W) ≤
          eLpNorm h p T.cover.volume := by
    have h2 := T.isIdentification_move m
    have h3 : T.cover.volume.restrict W ≤ T.cover.volume.restrict ((move m).source ∩ regular) := by
      rw [Measure.restrict_congr_set hW']
      exact Measure.restrict_mono (inter_subset_inter_left _ (hW.subset_source hm)) le_rfl
    have h4 : AEStronglyMeasurable h ((T.cover.volume.restrict ((move m).source ∩ regular)).map
      (move m)) := h2.map_restrict.symm ▸ hh.restrict
    refine ⟨(h4.comp_aemeasurable h2.aemeasurable).mono_measure h3,
      (eLpNorm_mono_measure _ h3).trans ?_⟩
    refine (eLpNorm_map_measure h4 h2.aemeasurable).symm.trans_le (eLpNorm_mono_measure _ ?_)
    exact h2.map_restrict.trans_le Measure.restrict_le_self
  rw [← eLpNorm_restrict_eq_of_support_subset (s := proj '' W) fun x hx => by_contra fun h =>
    hx (h0 x h)]
  refine (MetricFrame.eLpNorm_le_eLpNorm_comp_proj (T.restrict_image_le hW.isOpen) hg).trans ?_
  have h5 : eLpNorm (g ∘ proj) p (T.cover.volume.restrict W) ≤
      eLpNorm (∑ m ∈ s, fun u => h (move m u)) p (T.cover.volume.restrict W) := by
    refine eLpNorm_mono_enorm_ae ((ae_restrict_iff' hW.isOpen.measurableSet).2 ?_)
    filter_upwards [hr] with u hu huW
    rw [enorm_eq_self, enorm_eq_self, Finset.sum_apply]
    exact hgh u huW (not_not.1 hu)
  refine h5.trans ((eLpNorm_sum_le (fun m hm => (h1 m hm).1) hp).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun m hm => (h1 m hm).2).trans_eq (nsmul_eq_mul _ _)))

/-- **Covariant derivatives** of sums over the fibres. -/
theorem MetricBundle.IsSmooth.orderSize_le_sum [T2Space X] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : X → V}
    (hf : F.IsSmooth f) (hW : IsUniformized W s) {v : Cover I X → V} (hv : F.cover.IsSmooth v)
    (hc : HasCompactSupport v) (hvW : tsupport v ⊆ W)
    (h : ∀ u ∈ W, u ∈ regular → f (proj u) = ∑ m ∈ s, v (move m u)) (k : ℕ) {u : Cover I X}
    (hu : u ∈ W) (hur : u ∈ regular) :
    F.orderSize k f (proj u) ≤ ∑ m ∈ s, F.cover.orderSize k v (move m u) := by
  induction k generalizing V with
  | zero =>
    rw [orderSize_zero, h u hu hur]
    exact enorm_sum_le _ _
  | succ k ih =>
    have h1 : ∀ u ∈ W, u ∈ regular →
        F.gradient f (proj u) = ∑ m ∈ s, F.cover.gradient v (move m u) := fun u hu hur => by
      obtain ⟨f', hf', -, h1⟩ := F.exists_push hW hv hc hvW
      have h2 : f ∘ proj =ᶠ[𝓝 u] f' ∘ proj := by
        filter_upwards [(hW.isOpen.inter isOpen_regular).mem_nhds ⟨hu, hur⟩] with w hw
        exact (h w hw.1 hw.2).trans (h1 w hw.1 hw.2).1.symm
      ext i : 1
      rw [gradient_apply, ← Function.comp_apply (f := F.deriv i f), hf.deriv_comp_proj,
        InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h2, ← hf'.deriv_comp_proj,
        Function.comp_apply, (h1 u hu hur).2 i]
      exact (map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i)
        (fun m => F.cover.gradient v (move m u)) s).symm
    rw [orderSize_succ, h u hu hur]
    refine (add_le_add (enorm_sum_le _ _) (ih (isSmooth_gradient hf)
      (InstantonKnot.MetricBundle.isSmooth_gradient hv)
      (InstantonKnot.MetricBundle.hasCompactSupport_gradient hc) ?_ h1)).trans_eq
        Finset.sum_add_distrib.symm
    refine (closure_minimal (fun w hw => ?_) (isClosed_tsupport v)).trans hvW
    by_contra hw'
    exact hw (InstantonKnot.MetricBundle.gradient_eq_zero_of_notMem_tsupport hw')

end FurtherProofs.Orbifold
