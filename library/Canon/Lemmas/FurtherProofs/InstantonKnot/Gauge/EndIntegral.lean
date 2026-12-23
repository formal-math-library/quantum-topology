/-
Integrals over the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End

/-!
# Integrals over an end

A square integrable section over a manifold with a cylindrical end is square integrable over the
slices of the end, and the integrals over the slices are integrable.  So they have no positive lower
bound.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.End.lintegral_late_le`: the integral over the late part
  of an end.
* `FurtherProofs.InstantonKnot.MetricFrame.End.volume_univ`: manifolds with ends are infinitely
  large.
* `FurtherProofs.InstantonKnot.MetricFrame.End.eq_zero_of_le_lintegral`: lower bounds.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem eLpNorm_two_sq {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W] {μ : Measure α}
    (f : α → W) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

/-- Half lines are infinitely long. -/
private theorem volume_half {σ : ℝ} (hσ : σ * σ = 1) (t : ℝ) : volume {s | t < σ * s} = ⊤ := by
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul]
    exact Real.volume_Ioi
  · refine (congrArg volume (Set.ext fun s => ?_)).trans (Real.volume_Iio (a := -t))
    rw [mem_ofPred_eq, neg_one_mul, lt_neg, mem_Iio]

namespace MetricFrame.End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {n : ℕ} {T : MetricFrame I M (n + 1)}
  (e : T.End J) {t : ℝ} {f : M → ℝ≥0∞}

/-- The integral over the late part of an end. -/
theorem lintegral_late_le (ht : 0 ≤ t) (hf : AEMeasurable f T.volume) :
    ∫⁻ s in {s | t < e.sign * s}, ∫⁻ y, f (e.map (s, y)) ∂e.frame.volume ≤ ∫⁻ x, f x ∂T.volume := by
  have hsub : {s | t < e.sign * s} ×ˢ univ ⊆ e.map.source := fun p hp =>
    (e.mem_source_map p).2 (ht.trans_lt hp.1)
  have hm : AEMeasurable (fun p => f (e.map p)) (e.frame.cylinder.volume.restrict
      ({s | t < e.sign * s} ×ˢ univ)) := by
    refine AEMeasurable.mono_measure (AEMeasurable.comp_aemeasurable ?_
      e.isIdentification.aemeasurable) (Measure.restrict_mono hsub le_rfl)
    rw [e.isIdentification.map_restrict]
    exact hf.restrict
  refine le_trans (le_of_eq ?_) ((lintegral_mono_set hsub).trans
    ((e.isIdentification.lintegral_comp hf).trans_le (setLIntegral_le_lintegral _ _)))
  rw [MetricFrame.volume_cylinder] at hm ⊢
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hm ⊢
  exact (lintegral_prod _ hm).symm

/-- **Manifolds with an end** have infinite volume. -/
theorem volume_univ [Nonempty e.Slice] : T.volume univ = ⊤ := by
  refine top_unique (le_trans (le_of_eq ?_)
    ((e.lintegral_late_le le_rfl (f := fun _ => 1) aemeasurable_const).trans_eq lintegral_one))
  rw [lintegral_one, setLIntegral_const, volume_half e.sign_mul_self, ENNReal.mul_top]
  exact (isOpen_univ.measure_pos e.frame.volume univ_nonempty).ne'

/-- The integrals over the slices of an integrable function have no positive lower bound. -/
theorem eq_zero_of_le_lintegral (ht : 0 ≤ t) (hf : AEMeasurable f T.volume)
    (hf' : ∫⁻ x, f x ∂T.volume < ⊤) {c : ℝ≥0∞}
    (h : ∀ s, t < e.sign * s → c ≤ ∫⁻ y, f (e.map (s, y)) ∂e.frame.volume) : c = 0 := by
  have hm : MeasurableSet {s | t < e.sign * s} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).measurableSet
  have h1 := ((setLIntegral_mono' (μ := MeasureTheory.volume) hm h).trans
    (e.lintegral_late_le ht hf)).trans_lt hf'
  rw [setLIntegral_const, volume_half e.sign_mul_self] at h1
  by_contra h2
  exact h1.ne (ENNReal.mul_top h2)

end MetricFrame.End

end FurtherProofs.InstantonKnot
