/-
Bands of curves in a Riemannian surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryLength
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FrameCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopVolume

/-!
# Bands of curves

A band in a surface is a family of curves with one parameter.  We keep a bound for the lengths of
the curves and one for the size of the band, so that both can be carried to other surfaces.

## Main definitions and results

* `FurtherProofs.InstantonKnot.MetricFrame.IsBand`: bands with their two bounds.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_isBand`: the bounds exist.
* `FurtherProofs.InstantonKnot.MetricFrame.IsBand.comp`: isometries carry bands to bands.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Module

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [MeasurableSpace B]
  [BorelSpace B] {T : MetricFrame I B 2} {α : ℝ × ℝ → B} {a : ℝ} {c : ℝ≥0}

/-- **A band of curves** of the length `a` at most, whose measure is at most `c` times the area.
The second coordinate is the parameter of the curves. -/
structure MetricFrame.IsBand (T : MetricFrame I B 2) (α : ℝ × ℝ → B) (a : ℝ) (c : ℝ≥0) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ α
  injective_mfderiv (p : ℝ × ℝ) : p ∈ Icc 0 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I α p)
  sum_coeff_sq_le (p : ℝ × ℝ) : p ∈ Icc 0 1 →
    ∑ i, T.coeff i (α p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I α p (0, 1)) ^ 2 ≤ a ^ 2
  map_le : (MeasureSpace.volume.restrict (Icc (0 : ℝ × ℝ) 1)).map α ≤ (c : ℝ≥0∞) • T.volume

/-- **Immersed squares are bands.** -/
theorem MetricFrame.exists_isBand [T2Space B] [BoundarylessManifold I B] (T : MetricFrame I B 2)
    (hα : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ α)
    (hα' : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I α p)) :
    ∃ a c, T.IsBand α a c := by
  have h1 : finrank ℝ E = 2 := (finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt
    (T.mem_source_index (α 0)))).trans (Fintype.card_fin 2)
  have : (MeasureSpace.volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod MeasureSpace.volume MeasureSpace.volume).IsAddHaarMeasure
  obtain ⟨C, hC0, hC⟩ := exists_mfderiv_eq_sum T hα (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1))
  obtain ⟨c, -, hc⟩ := exists_map_restrict_le T hα (by simp [h1]) isCompact_Icc hα'
  refine ⟨2 * C, c, hα, hα', fun p hp => ?_, hc⟩
  obtain ⟨b, hb, hb'⟩ := hC p hp (0, 1)
  have h2 (i : Fin 2) : b i ^ 2 ≤ C ^ 2 :=
    sq_le_sq.2 (((hb' i).trans_eq (by simp)).trans (le_abs_self C))
  rw [hb]
  simp only [T.coeff_sum_smul]
  rw [Fin.sum_univ_two]
  nlinarith [h2 0, h2 1]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {B' : Type*} [TopologicalSpace B'] [ChartedSpace H' B']
  [IsManifold I' ∞ B'] [MeasurableSpace B'] [BorelSpace B'] {T' : MetricFrame I' B' 2}

/-- **Isometries carry bands to bands.** -/
theorem MetricFrame.IsBand.comp [BoundarylessManifold I B] [SigmaCompactSpace B]
    (h : T.IsBand α a c) {j : OpenPartialHomeomorph B B'} (hj : T.IsIsometry T' j) (hαj : ∀ p, α p ∈ j.source) :
    T'.IsBand (j ∘ α) a c := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I' ∞ (j ∘ α) := fun p =>
    (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds (hαj p))).comp p (h.contMDiff p)
  have h2 (p v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I' (j ∘ α) p v =
      mfderiv I I' j (α p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I α p v) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] E' => L v) (mfderiv_comp p ((hj.contMDiffOn.contMDiffAt
      (j.open_source.mem_nhds (hαj p))).mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)))
  refine ⟨h1, fun p hp => (injective_iff_map_eq_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I' (j ∘ α) p)).2
    fun v hv => ?_, fun p hp => ?_, ?_⟩
  · have h3 := (hj.sum_coeff_sq_eq (hαj p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I α p v)).symm.trans
      (congrArg (fun w => ∑ i, T'.coeff i (j (α p)) w ^ 2) ((h2 p v).symm.trans hv))
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) I α p v = 0 := by
      rw [← T.sum_coeff_smul (α p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I α p v)]
      simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Finset.sum_eq_zero_iff_of_nonneg, sq_nonneg, implies_true,
        Finset.mem_univ, forall_const, pow_eq_zero_iff] at h3
      simp [h3]
    exact h.injective_mfderiv p hp (h4.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I α p)).symm)
  · rw [h2]
    exact (hj.sum_coeff_sq_eq (hαj p) _).trans_le (h.sum_coeff_sq_le p hp)
  · obtain ⟨S, hS, hm, h3, -⟩ := hj.exists_regauge
    rw [← T'.volume_regauge hS hm]
    refine Measure.le_iff.2 fun s hs => ?_
    have h4 : (j ∘ α) ⁻¹' s = α ⁻¹' (j ⁻¹' s ∩ j.source) := by
      ext p
      simp [hαj p]
    have h5 : MeasurableSet (j ⁻¹' s ∩ j.source) := by
      rw [inter_comm, ← Subtype.image_preimage_coe]
      exact j.open_source.measurableSet.subtype_image
        (j.isOpenEmbedding_restrict.continuous.measurable hs)
    rw [Measure.map_apply h1.continuous.measurable hs, h4,
      ← Measure.map_apply h.contMDiff.continuous.measurable h5]
    refine (h.map_le _).trans (mul_le_mul_right ?_ _)
    refine le_trans ?_ (Measure.restrict_apply_le j.target s)
    rw [← h3.map_restrict, Measure.map_apply_of_aemeasurable h3.aemeasurable hs,
      Measure.restrict_apply' j.open_source.measurableSet]
    exact le_rfl

end FurtherProofs.InstantonKnot
