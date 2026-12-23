/-
The energy of a connection on an end as an integral of the energies of its slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitEnergy

/-!
# The energy on an end

A connection on a four-manifold is a connection on the cylinder on each end.  The energies of the
slices there are bounded by the energy of the connection.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.End.ofReal_integral_sliceEnergy_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {τ : M → ℝ} {A : M → FormSpace}

/-- **The energy of the slices** of a connection on an end. -/
theorem QuaternionBundle.End.ofReal_integral_sliceEnergy_le (e : F.End J) (hτ : Continuous τ)
    (he : ∀ p : ℝ × e.toEnd.Slice, 0 < e.toEnd.sign * p.1 →
      τ (e.toEnd.map p) = e.toEnd.sign * p.1) (hA : F.IsConnection A)
    {D : ℝ × e.toEnd.Slice → FormSpace} (hD : e.bundle.cylinder.IsConnection D) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hDA : ∀ p : ℝ × e.toEnd.Slice, e.toEnd.sign * p.1 ∈ Icc a b →
      D =ᶠ[𝓝 p] A ∘ e.toEnd.map) :
    ENNReal.ofReal (∫ s in a..b, e.bundle.sliceEnergy D (e.toEnd.sign * s)) ≤
      ∫⁻ x in {x | τ x ∈ Icc a b}, F.endDensity τ A x ∂T.volume := by
  have hg := hD.continuous_sum_sq_curvature_zero
  have hg0 (p : ℝ × e.toEnd.Slice) :
      0 ≤ ∑ i : Fin 3, ‖e.bundle.cylinder.curvature D 0 i.succ p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : MeasurableSet {t : ℝ | e.toEnd.sign * t ∈ Icc a b} :=
    measurableSet_Icc.preimage (measurable_const_mul e.toEnd.sign)
  have hm : MeasurePreserving (fun t : ℝ => e.toEnd.sign * t) volume volume := by
    rcases mul_self_eq_one_iff.1 e.toEnd.sign_mul_self with h | h
    · simp only [h, one_mul]
      exact MeasurePreserving.id volume
    · simpa [h] using Measure.measurePreserving_neg (volume : Measure ℝ)
  -- the integral over the slices
  have h1 : ENNReal.ofReal (∫ s in a..b, e.bundle.sliceEnergy D (e.toEnd.sign * s)) =
      ∫⁻ t in {t : ℝ | e.toEnd.sign * t ∈ Icc a b}, ENNReal.ofReal (e.bundle.sliceEnergy D t) := by
    have hc := hD.continuous_sliceEnergy
    have hc' : Continuous fun s => e.bundle.sliceEnergy D (e.toEnd.sign * s) :=
      hc.comp (continuous_const.mul continuous_id)
    rw [← hm.setLIntegral_comp_preimage hS hc.measurable.ennreal_ofReal,
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hc'.integrableOn_Icc
        (ae_of_all _ fun _ => e.bundle.sliceEnergy_nonneg D _)]
    congr 3
    ext s
    rw [mem_preimage, mem_ofPred_eq, ← mul_assoc, e.toEnd.sign_mul_self, one_mul]
  have h2 : ∫⁻ t in {t : ℝ | e.toEnd.sign * t ∈ Icc a b},
      ENNReal.ofReal (e.bundle.sliceEnergy D t) =
        ∫⁻ p in {t : ℝ | e.toEnd.sign * t ∈ Icc a b} ×ˢ univ, ENNReal.ofReal
          (∑ i : Fin 3, ‖e.bundle.cylinder.curvature D 0 i.succ p‖ ^ 2)
            ∂e.toEnd.frame.cylinder.volume := by
    have := J.secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact H' e.toEnd.Slice
    rw [MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hg.measurable.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun t => ?_
    exact ofReal_integral_eq_lintegral_ofReal
      ((hg.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun y => hg0 (t, y))
  have hm := measurable_endDensity hA hτ.measurable
  have hI : MeasurableSet {x | τ x ∈ Icc a b} := hτ.measurable measurableSet_Icc
  have h3 := e.isIdentification.lintegral_comp (hm.indicator hI).aemeasurable
  rw [h1, h2, ← lintegral_indicator hI]
  refine le_trans ?_ (h3.trans_le (setLIntegral_le_lintegral _ _))
  rw [← lintegral_indicator e.toEnd.map.open_source.measurableSet,
    ← lintegral_indicator (hS.prod .univ)]
  refine lintegral_mono fun p => indicator_apply_le' (fun hp => ?_) fun _ => zero_le
  have hp0 : 0 < e.toEnd.sign * p.1 := ha.trans_le hp.1.1
  have hps := (e.toEnd.mem_source_map p).2 hp0
  have hpI : e.toEnd.map p ∈ {x | τ x ∈ Icc a b} := by
    rw [mem_ofPred_eq, he p hp0]
    exact hp.1
  rw [indicator_of_mem hps, indicator_of_mem hpI, endDensity, he p hp0, if_pos hp0]
  simp only [curvature_congr (hDA p hp.1), curvature_comp (F' := e.bundle.cylinder)
    e.isIdentification hps (hA.1.isDiffAt _), le_refl]

end FurtherProofs.InstantonKnot
