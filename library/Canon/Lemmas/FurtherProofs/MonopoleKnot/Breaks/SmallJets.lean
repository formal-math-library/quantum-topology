/-
Dominated sections which tend to zero are small with two derivatives in square mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Smooth

/-!
# Small sections of class `L²_2`

Smooth sections which tend to zero with two derivatives at each point tend to zero in the norm of
`L²_2`, if one function in `L²` bounds them.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.eventually_exists_isSecondJet`: such sections.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {τ : M → ℝ}

/-- **Dominated sections which tend to zero** are small in `L²_2`. -/
theorem eventually_exists_isSecondJet (hτ : IsSecondExhaustion T τ) {w : ℕ → M → V}
    (hw : ∀ i, F.IsSmooth (w i)) {b : M → ℝ} (hb : MemLp b 2 T.volume)
    (h : ∀ᶠ i in atTop, ∀ y, F.orderSize 2 (w i) y ≤ ENNReal.ofReal (b y))
    (h0 : ∀ y, Tendsto (fun i => F.orderSize 2 (w i) y) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ J : F.secondJets, F.IsSecondJet J.1 (w i) ∧ ‖J‖ ≤ δ := by
  have h1 : Tendsto (fun i => eLpNorm (F.orderSize 2 (w i)) 2 T.volume) atTop (𝓝 0) := by
    have h2 := tendsto_lintegral_filter_of_dominated_convergence (μ := T.volume) (f := fun _ => 0)
      (F := fun i y => F.orderSize 2 (w i) y ^ 2) (fun y => ‖b y‖ₑ ^ 2)
      (.of_forall fun i => (measurable_orderSize 2 (hw i)).pow_const 2)
      (h.mono fun i hi => ae_of_all _ fun y => pow_le_pow_left₀ zero_le
        ((hi y).trans (Real.ofReal_le_enorm _)) 2) ?_ (ae_of_all _ fun y => ?_)
    · have h3 := h2.ennrpow_const (1 / 2)
      simpa [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top] using h3
    · have h3 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hb.2
      simpa using h3.ne
    · simpa using ENNReal.Tendsto.pow (n := 2) (h0 y)
  filter_upwards [h1.eventually_le_const (ENNReal.ofReal_pos.2 (show 0 < δ / 4 by positivity))]
    with i hi
  have h2 {W : Type _} [NormedAddCommGroup W] {g : M → W}
      (hg : ∀ y, ‖g y‖ₑ ≤ F.orderSize 2 (w i) y) :
      eLpNorm g 2 T.volume ≤ ENNReal.ofReal (δ / 4) :=
    (eLpNorm_mono_enorm fun y => (hg y).trans_eq (enorm_eq_self _).symm).trans hi
  have h3 := h2 (g := w i) fun y => le_self_add
  have h4 := h2 (g := F.gradient (w i)) fun y => le_self_add.trans le_add_self
  have h5 := h2 (g := F.forms.gradient (F.gradient (w i))) fun y => le_add_self.trans le_add_self
  have hg := isSmooth_gradient (hw i)
  obtain ⟨J, hJ⟩ := exists_isSecondJet_of_memLp hτ (hw i)
    ⟨(hw i).stronglyMeasurable.aestronglyMeasurable, h3.trans_lt ENNReal.ofReal_lt_top⟩
    ⟨hg.stronglyMeasurable.aestronglyMeasurable, h4.trans_lt ENNReal.ofReal_lt_top⟩
    ⟨(isSmooth_gradient hg).stronglyMeasurable.aestronglyMeasurable,
      h5.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨J, hJ, (ENNReal.ofReal_le_ofReal_iff hδ.le).1 ?_⟩
  have h6 := hJ.enorm_le.trans (add_le_add (add_le_add h3 h4) (add_le_add h4 h5))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ofReal_norm] at h6
  exact h6.trans_eq (congrArg _ (by ring))

end FurtherProofs.InstantonKnot.MetricBundle
