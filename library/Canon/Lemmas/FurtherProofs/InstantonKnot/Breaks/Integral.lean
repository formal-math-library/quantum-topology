/-
Integrals over the pieces of a four-manifold with ends or with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic

/-!
# Integrals over pieces

An integral over a manifold with cylindrical ends is the sum of those over a compact piece and over
the ends.  An integral over a manifold with a long neck is the sum of those over its halves.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.integral_eq_add`: manifolds with ends.
* `FurtherProofs.InstantonKnot.LongNeck.integral_eq_add`: manifolds with a long neck.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']

/-- **Integrals over a manifold with ends.** -/
theorem IsEndSystem.integral_eq_add {T : MetricFrame I M (n + 1)} {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {κ : Type*} [Fintype κ] {Φ : κ → T.End J} {τ : M → ℝ} (h : IsEndSystem τ Φ)
    (hf : Integrable f T.volume) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, f x ∂T.volume = ∫ x in {x | τ x ≤ t}, f x ∂T.volume +
      ∑ k, ∫ p in {p | t < (Φ k).sign * p.1}, f ((Φ k).map p) ∂(Φ k).frame.cylinder.volume := by
  have hm : MeasurableSet {x | τ x ≤ t} :=
    measurableSet_le h.contMDiff.continuous.measurable measurable_const
  have hg := hf.indicator hm.compl
  rw [← integral_add_compl hm hf]
  congr 1
  have h1 : {x | τ x ≤ t}ᶜ ⊆ {x | 0 < τ x} := fun x hx => ht.trans_lt (not_le.1 hx)
  rw [← inter_eq_right.2 h1, ← setIntegral_indicator hm.compl, h.setIntegral_eq_sum hg]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : MeasurableSet {p : ℝ × (Φ k).Slice | t < (Φ k).sign * p.1} :=
    measurableSet_lt measurable_const (measurable_fst.const_mul _)
  rw [← integral_indicator h2]
  refine integral_congr_ae (.of_forall fun p => ?_)
  by_cases hp : p ∈ (Φ k).map.source
  · have h3 := h.apply_map k p hp
    by_cases hp' : t < (Φ k).sign * p.1
    · rw [indicator_of_mem (show p ∈ {p | t < (Φ k).sign * p.1} from hp'),
        MetricFrame.End.pull_apply _ hp, indicator_of_mem]
      rw [← h3] at hp'
      exact not_le.2 hp'
    · rw [indicator_of_notMem (show p ∉ {p | t < (Φ k).sign * p.1} from hp'),
        MetricFrame.End.pull_apply _ hp, indicator_of_notMem]
      rw [← h3, not_lt] at hp'
      exact not_not.2 hp'
  · rw [MetricFrame.End.pull, indicator_of_notMem hp, indicator_of_notMem]
    exact fun hp' => hp (((Φ k).mem_source_map p).2 (ht.trans_lt hp'))

variable {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I' L] [SigmaCompactSpace L] {T : MetricFrame I M n}
  {T' : MetricFrame I' L n} {s : L → ℝ} {r : ℝ}

/-- Integrals over a part of one half of a long neck. -/
theorem MetricFrame.IsNeckHalf.setIntegral_eq {j : OpenPartialHomeomorph L M} {σ : M → ℝ}
    (h : T'.IsNeckHalf T j s σ r) (hσ : Measurable σ) (hs : Measurable s)
    (hf : Integrable f T.volume) {B : Set ℝ} (hB : MeasurableSet B) (hBr : B ⊆ Iio r) :
    ∫ y in σ ⁻¹' B, f y ∂T.volume = ∫ x in {x | s x - r ∈ B}, f (j x) ∂T'.volume := by
  have hm := hσ hB
  have hm' : MeasurableSet {x | s x - r ∈ B} := (hs.sub_const r) hB
  have h1 : σ ⁻¹' B ⊆ j.target := fun y hy => by
    rw [h.target_eq]
    exact hBr hy
  have h2 : {x | s x - r ∈ B} ⊆ j.source := fun x hx => by
    have h2 : s x - r < r := hBr hx
    rw [h.source_eq]
    exact (sub_lt_iff_lt_add.1 h2).trans_eq (two_mul r).symm
  rw [← inter_eq_right.2 h1, ← setIntegral_indicator hm,
    ← h.toIsIdentification.integral_comp (hf.indicator hm).aestronglyMeasurable,
    ← inter_eq_right.2 h2, ← setIntegral_indicator hm']
  refine setIntegral_congr_fun j.open_source.measurableSet fun x hx => ?_
  have h3 : j x ∈ σ ⁻¹' B ↔ s x - r ∈ B := by
    rw [h.source_eq] at hx
    rw [mem_preimage, h.apply_eq x hx]
  by_cases hx' : s x - r ∈ B
  · rw [indicator_of_mem (h3.2 hx'), indicator_of_mem (show x ∈ {x | s x - r ∈ B} from hx')]
  · rw [indicator_of_notMem (mt h3.1 hx'),
      indicator_of_notMem (show x ∉ {x | s x - r ∈ B} from hx')]

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] {T'' : MetricFrame I'' R n} {s' : R → ℝ}

/-- **Integrals over a manifold with a long neck.** -/
theorem LongNeck.integral_eq_add (X : LongNeck T' s T'' s' T r) (hf : Integrable f T.volume) :
    ∫ y, f y ∂T.volume = ∫ x in {x | s x ≤ r}, f (X.left x) ∂T'.volume +
      ∫ x in {x | s' x < r}, f (X.right x) ∂T''.volume := by
  have hX := X.isNeckTime.contMDiff.continuous.measurable
  have h1 := X.isNeckHalf_left.setIntegral_eq hX
    X.isNeckTime_left.contMDiff.continuous.measurable hf measurableSet_Iic
    (Iic_subset_Iio.2 X.pos)
  have h2 := X.isNeckHalf_right.setIntegral_eq hX.neg
    X.isNeckTime_right.contMDiff.continuous.measurable hf measurableSet_Iio
    (Iio_subset_Iio X.pos.le)
  simp only [mem_Iic, mem_Iio, sub_nonpos, sub_neg] at h1 h2
  have h3 : (fun y => -X.time y) ⁻¹' Iio 0 = (X.time ⁻¹' Iic 0)ᶜ := by
    ext y
    simp
  rw [← h1, ← h2, ← integral_add_compl (hX measurableSet_Iic) hf, h3]

end FurtherProofs.InstantonKnot
