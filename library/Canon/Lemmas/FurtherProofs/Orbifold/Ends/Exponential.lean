/-
Exponential functions of the time are integrable on manifolds with finitely many ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume

/-!
# Exponential functions of the time

On a manifold with finitely many ends with compact slices, the function `x ↦ exp (-δ τ(x))` of the
time `τ` is integrable for every `δ > 0`.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.integrable_exp`: the function is integrable.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ} {n : ℕ}
  {T : MetricFrame I M (n + 1)} {Φ : κ → T.End J}

/-- **Exponential functions of the time are integrable.** -/
theorem IsEndSystem.integrable_exp (h : IsEndSystem τ Φ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x => Real.exp (-δ * τ x)) T.volume := by
  have hc : Continuous fun x => Real.exp (-δ * τ x) :=
    Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)
  have h1 : (univ : Set M) = {x | τ x ≤ 0} ∪ ⋃ k, (Φ k).map.target := by
    rw [h.iUnion_target]
    exact (eq_univ_of_forall fun x => le_or_gt (τ x) 0).symm
  rw [← integrableOn_univ, h1, integrableOn_union, integrableOn_finite_iUnion]
  refine ⟨hc.locallyIntegrable.integrableOn_isCompact (h.isCompact_le 0), fun k => ?_⟩
  have h2 : IntegrableOn (fun t => Real.exp (-δ * ((Φ k).sign * t))) {t | 0 < (Φ k).sign * t} := by
    rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with h3 | h3 <;> rw [h3]
    · simp only [one_mul]
      exact integrableOn_exp_mul_Ioi (neg_lt_zero.2 hδ) 0
    · simp only [neg_one_mul, neg_mul_neg, neg_pos]
      exact (integrableOn_exp_mul_Iic hδ 0).mono_set Iio_subset_Iic_self
  have h3 : (Φ k).map.source = {t | 0 < (Φ k).sign * t} ×ˢ univ := by
    ext p
    simp [(Φ k).mem_source_map]
  rw [IntegrableOn, ← (Φ k).isIdentification.map_restrict,
    integrable_map_measure hc.aestronglyMeasurable (Φ k).isIdentification.aemeasurable]
  refine IntegrableOn.congr_fun (f := fun p : ℝ × (Φ k).Slice =>
    Real.exp (-δ * ((Φ k).sign * p.1))) ?_ (fun p hp => ?_) (Φ k).map.open_source.measurableSet
  · rw [h3, IntegrableOn, MetricFrame.volume_cylinder, ← Measure.prod_restrict]
    exact h2.comp_fst _
  · exact congrArg (fun t => Real.exp (-δ * t)) (h.apply_map k p hp).symm

end FurtherProofs.Orbifold
