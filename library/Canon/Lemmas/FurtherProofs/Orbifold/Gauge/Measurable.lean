/-
Smooth sections over orbifolds are measurable and have a continuous length.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume

/-!
# Smooth sections over orbifolds and the volume

A smooth section over an orbifold and its covariant derivatives are measurable, since they are so on
the manifold, and the length of the section is continuous.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.continuous_norm`: the length is continuous.
* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.stronglyMeasurable`: smooth sections are
  measurable.
* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.memLp_restrict`,
  `FurtherProofs.Orbifold.MetricBundle.IsSmooth.memLp_deriv_restrict`: smooth sections and their
  covariant derivatives are in every Lebesgue space on compact sets.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {f : X → V}

/-- **The length of a smooth section is continuous.** -/
theorem IsSmooth.continuous_norm (hf : F.IsSmooth f) : Continuous fun x => ‖f x‖ :=
  (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2
    (InstantonKnot.MetricBundle.IsSmooth.continuous_norm hf)

/-- The covariant derivatives vanish outside the support of a section. -/
theorem deriv_eq_zero_of_notMem_tsupport (i : Fin n) {x : X} (hx : x ∉ tsupport f) :
    F.deriv i f x = 0 := by
  rw [← gradient_apply, gradient_eq_zero_of_notMem_tsupport hx, PiLp.zero_apply]

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]

/-- **Smooth sections are measurable.** -/
theorem IsSmooth.stronglyMeasurable (hf : F.IsSmooth f) : StronglyMeasurable f := by
  have h := (InstantonKnot.MetricBundle.IsSmooth.stronglyMeasurable hf).comp_measurable
    (measurable_lift (X := X))
  have h1 : (f ∘ proj) ∘ (lift : X → Cover I X) = f := funext fun x => congrArg f (proj_lift x)
  rwa [h1] at h

/-- **The covariant derivatives of a smooth section are measurable.** -/
theorem IsSmooth.stronglyMeasurable_deriv (hf : F.IsSmooth f) (j : Fin n) :
    StronglyMeasurable (F.deriv j f) :=
  (InstantonKnot.MetricBundle.IsSmooth.stronglyMeasurable_deriv hf j).comp_measurable
    measurable_lift

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space X]

section Volume

variable (hf : F.IsSmooth f) (p : ℝ≥0∞)
include hf

/-- **Smooth sections are in every Lebesgue space** on compact sets. -/
theorem IsSmooth.memLp_restrict {K : Set X} (hK : IsCompact K) :
    MemLp f p (T.volume.restrict K) := by
  have : IsFiniteMeasure (T.volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous_norm.continuousOn
  exact MemLp.of_bound hf.stronglyMeasurable.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => by simpa using hC x hx)

/-- The covariant derivatives of smooth sections are in every Lebesgue space on compact sets. -/
theorem IsSmooth.memLp_deriv_restrict (j : Fin n) {K : Set X} (hK : IsCompact K) :
    MemLp (F.deriv j f) p (T.volume.restrict K) := by
  have : IsFiniteMeasure (T.volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hf.exists_norm_deriv_le hK
  exact MemLp.of_bound (hf.stronglyMeasurable_deriv j).aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx j)

/-- Smooth sections with compact support are in every Lebesgue space. -/
theorem IsSmooth.memLp (hc : HasCompactSupport f) : MemLp f p T.volume := by
  rw [← indicator_eq_self.2 (subset_tsupport f),
    memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet]
  exact hf.memLp_restrict p hc

/-- The covariant derivatives of smooth sections with compact support are in every Lebesgue
space. -/
theorem IsSmooth.memLp_deriv (hc : HasCompactSupport f) (j : Fin n) :
    MemLp (F.deriv j f) p T.volume := by
  have h : (tsupport f).indicator (F.deriv j f) = F.deriv j f :=
    indicator_eq_self.2 fun x hx => by_contra fun h => hx (deriv_eq_zero_of_notMem_tsupport j h)
  rw [← h, memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet]
  exact hf.memLp_deriv_restrict p j hc

end Volume

/-- The covariant derivative of a smooth section with compact support is in every Lebesgue space. -/
theorem IsSmooth.memLp_gradient (hf : F.IsSmooth f) (hc : HasCompactSupport f) (p : ℝ≥0∞) :
    MemLp (F.gradient f) p T.volume :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap.comp_memLp'
    (memLp_pi_iff.2 fun i => hf.memLp_deriv p hc i)

end FurtherProofs.Orbifold.MetricBundle
