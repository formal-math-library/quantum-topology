/-
The averages of a slice term on all slices of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume

/-!
# Averages on the slices

The averages of a slice term act on the functions on a cylinder, on each slice by itself.  They are
bounded on all Lebesgue spaces of the cylinder with the same bound.

## Main definitions

* `FurtherProofs.PropertyP.Majorant.prod J ν hJ`: averages on one factor of a product.
* `FurtherProofs.InstantonKnot.SliceTerm.cylinderMajorant S`: the averages on the slices.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

section Prod

private theorem eLpNorm_rpow_toReal {X : Type*} [MeasurableSpace X] (κ : Measure X) (g : X → ℝ≥0∞)
    {p : ℝ≥0∞} (h0 : p ≠ 0) (h : p ≠ ⊤) :
    eLpNorm g p κ ^ p.toReal = ∫⁻ x, g x ^ p.toReal ∂κ := by
  rw [eLpNorm_eq_eLpNorm' h0 h, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos h0 h)]
  simp only [enorm_eq_self]

variable {α N : Type*} [MeasurableSpace α] [MeasurableSpace N] {μ : Measure N} [SFinite μ]

/-- **Averages on one factor of a product.** -/
def PropertyP.Majorant.prod (J : Majorant μ) (ν : Measure α) [SFinite ν]
    (hJ : ∀ f : α × N → ℝ≥0∞, Measurable f →
      Measurable fun p : α × N => J.toFun (fun y => f (p.1, y)) p.2) : Majorant (ν.prod μ) where
  toFun f p := J.toFun (fun y => f (p.1, y)) p.2
  bound := J.bound
  mono h p := J.mono (fun y => h (p.1, y)) p.2
  add_le hf hh p := J.add_le (hf.comp measurable_prodMk_left) (hh.comp measurable_prodMk_left) p.2
  smul c _ hf := funext fun p => congrFun (J.smul c (hf.comp measurable_prodMk_left)) p.2
  measurable hf := hJ _ hf
  eLpNorm_le {f p} hf hp := by
    rcases eq_or_ne p ⊤ with rfl | hp'
    · have h1 : ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, f (t, y) ≤ eLpNorm f ⊤ (ν.prod μ) :=
        Measure.ae_ae_of_ae_prod (ae_le_eLpNormEssSup (f := f) (μ := ν.prod μ))
      refine essSup_le_of_ae_le _ ((Measure.ae_prod_iff_ae_ae
        (measurableSet_le (hJ f hf).enorm measurable_const)).2 ?_)
      filter_upwards [h1] with t ht
      have h2 := J.eLpNorm_le (hf.comp (measurable_prodMk_left (x := t))) hp
      filter_upwards [ae_le_eLpNormEssSup (f := J.toFun fun y => f (t, y)) (μ := μ)] with y hy
      exact hy.trans (h2.trans (mul_le_mul_right (essSup_le_of_ae_le _ ht) _))
    · have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
      have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
      rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        eLpNorm_rpow_toReal _ _ hp0 hp', eLpNorm_rpow_toReal _ _ hp0 hp',
        lintegral_prod _ ((hJ f hf).pow_const _).aemeasurable,
        lintegral_prod _ (hf.pow_const _).aemeasurable,
        ← lintegral_const_mul _ (hf.pow_const _).lintegral_prod_right']
      refine lintegral_mono fun t => ?_
      have h1 := ENNReal.rpow_le_rpow
        (J.eLpNorm_le (hf.comp (measurable_prodMk_left (x := t))) hp) hr.le
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hr.le, eLpNorm_rpow_toReal _ _ hp0 hp',
        eLpNorm_rpow_toReal _ _ hp0 hp'] at h1

end Prod

namespace InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SecondCountableTopology N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

/-- **The averages of a slice term on all slices of the cylinder.** -/
def cylinderMajorant (S : SliceTerm F) : PropertyP.Majorant T.cylinder.volume :=
  { S.majorant.prod (volume : Measure ℝ) fun _ => S.measurable_majorant with
    eLpNorm_le := fun hf hp => by
      rw [T.volume_cylinder]
      exact (S.majorant.prod (volume : Measure ℝ) fun _ => S.measurable_majorant).eLpNorm_le hf hp }

theorem cylinderMajorant_apply (S : SliceTerm F) (f : ℝ × N → ℝ≥0∞) (t : ℝ) (x : N) :
    S.cylinderMajorant.toFun f (t, x) = S.majorant.toFun (fun y => f (t, y)) x := rfl

end InstantonKnot.SliceTerm

end FurtherProofs
