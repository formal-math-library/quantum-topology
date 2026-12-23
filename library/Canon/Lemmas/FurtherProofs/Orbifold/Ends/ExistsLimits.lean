/-
Solutions of finite energy on a four-orbifold with ends have limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndModels
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExtendSection

/-!
# Solutions of finite energy have limits

A solution of the perturbed equation of anti-self-duality on a four-orbifold with ends has limits at
the ends, if its energy is finite and the perturbations of the slices are regular.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_mem_withLimits`: the limits.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {A : M → FormSpace}

/-- **Solutions of finite energy have limits** at the ends. -/
theorem QuaternionBundle.Ends.exists_mem_withLimits (W : F.Ends N ε)
    (hN : ∀ k, (N k).term.IsRegular) (hA : F.IsConnection A)
    (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R)
    (hE : ∫⁻ x, F.endDensity W.time A x ∂T.volume ≠ ⊤) : ∃ x, A ∈ W.withLimits x := by
  have hτ := W.isEndSystem.contMDiff.continuous
  have (k : κ) : ConnectedSpace (W.toEnd k).toEnd.Slice :=
    inferInstanceAs (ConnectedSpace (N k).Slice)
  obtain ⟨δ, hδ, h1⟩ := IsEndSystem.exists_isQuiet_of_calm (Φ := W.toEnd) W.isEndSystem hN
  obtain ⟨r, -, h2⟩ := h1 1 one_pos
  choose R hR using h
  obtain ⟨R₀, hR₀⟩ := Finite.exists_le R
  -- the equation of the slices
  choose Q hQ using fun A : M → FormSpace => W.isEndSystem.exists_map_eq_apply
    fun k (p : ℝ × (N k).Slice) => liftForm ((N k).term.toFun ((W.toEnd k).slice A p.1) p.2)
  have h3 : Tendsto (fun a : ℝ => ∫⁻ x in {x | a < W.time x}, F.endDensity W.time A x ∂T.volume)
      atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := T.volume.withDensity (F.endDensity W.time A))
      (s := fun a : ℝ => {x | a < W.time x})
      (fun a => (measurableSet_lt measurable_const hτ.measurable).nullMeasurableSet)
      (fun a b hab x hx => hab.trans_lt hx) ⟨0, ((measure_mono (subset_univ _)).trans_lt (by
        rw [withDensity_apply _ .univ, setLIntegral_univ]; exact hE.lt_top)).ne⟩
    have h2 : ⋂ a : ℝ, {x | a < W.time x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => lt_irrefl (W.time x) (mem_iInter.1 hx (W.time x))
    rw [h2, measure_empty] at h1
    refine h1.congr fun a => ?_
    rw [Function.comp_apply, withDensity_apply _ (measurableSet_lt measurable_const hτ.measurable)]
  obtain ⟨a, ha, ha'⟩ := ((h3.eventually_le_const (ENNReal.coe_pos.2 hδ)).and
    (eventually_ge_atTop (max R₀ 0))).exists
  obtain ⟨haR, ha0⟩ := max_le_iff.1 ha'
  obtain ⟨x, hx⟩ := h2 Q A a hA (fun k B _ t y ht => hQ B k (t, y)
    (((W.endAt k).mem_source_map _).2 (ha0.trans_lt ht))) ha0 (fun y hy => by
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (ha0.trans_lt hy)
      rw [W.isEndSystem.apply_map k p hp] at hy
      rw [hQ A k p hp]
      refine PiLp.ext (Fin.cases (add_zero 0) fun i => hR k p.1 p.2 ?_ i)
      exact ((hR₀ k).trans haR).trans_lt hy) ha
  obtain ⟨B, hBc, hB⟩ := exists_isConnection_eq (Φ := W.toEnd) W.isEndSystem fun k => (x k).out.2.1
  obtain ⟨_, h4, w, hw, hw'⟩ := hx B hB
  rw [mem_singleton_iff.1 h4] at hw hw'
  have h5 {y : M} (hy : a + r + 1 < W.time y) : a + r < W.time y := (lt_add_one _).trans hy
  refine ⟨x, mem_withLimits_of_far (Φ := W.toEnd) (B := B) (R := 1) (t := a + r + 1) (C := 1)
    (w := w) W.isEndSystem hA (fun k => ⟨(x k).out, Quotient.out_eq _, hB k⟩)
    (fun y hy => ⟨⟨(hw y (h5 hy)).1, (hw y (h5 hy)).2.1⟩, (hw y (h5 hy)).2.2⟩) ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf, hfw⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F.toMetricBundle)
      (isClosed_le continuous_const hτ) (isOpen_lt continuous_const hτ)
      (fun y (hy : a + r + 1 ≤ W.time y) => (lt_add_one _).trans_le hy) fun y hy => (hw y hy).1
    refine ((QuaternionBundle.stronglyMeasurable_gaugeTransform hf hA.1.stronglyMeasurable).sub
      hBc.1.stronglyMeasurable).aestronglyMeasurable.congr
        ((ae_restrict_mem (measurableSet_lt measurable_const hτ.measurable)).mono fun y
          (hy : a + r + 1 < W.time y) => ?_)
    exact congrArg (· - B y) (QuaternionBundle.gaugeTransform_congr (hfw y hy.le))
  · exact ((eLpNorm_mono_measure _ (Measure.restrict_mono (fun y => h5) le_rfl)).trans
      (hw' 2 (.inl rfl))).trans_lt ENNReal.coe_lt_top

end FurtherProofs.Orbifold
