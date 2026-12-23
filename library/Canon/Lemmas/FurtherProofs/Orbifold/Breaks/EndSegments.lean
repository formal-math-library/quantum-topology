/-
Late times on the ends of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitSlices

/-!
# Late times on the ends

A solution on a four-orbifold with cylindrical ends is near its limits at late times.  Beyond these
times it has little energy, and its charge is almost the charge before them.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_late_time`: the times.
-/

open scoped Topology
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {x : ∀ k, (N k).CriticalClass}

/-- Late times at which a solution is near its limits, with little energy and charge beyond. -/
theorem exists_late_time [Finite κ] (hN : ∀ k, (N k).term.IsRegular) {A : M → FormSpace}
    (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
    (hs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) {δ : ℝ} (hδ : 0 < δ) (r c : ℝ) :
    ∃ b, c ≤ b ∧ (∀ k, W.IsNearAfter A k (x k) δ b) ∧
      ∫⁻ x in {x | b - r < W.time x}, F.endDensity W.time A x ∂T.volume ≤ ENNReal.ofReal δ ∧
      |F.charge A - (Real.pi ^ 2)⁻¹ * ∫ x in {x | W.time x ≤ b},
        F.chargeDensity A x ∂T.volume| ≤ δ := by
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  obtain ⟨R, hR⟩ := Ends.exists_isNearAfter hA hx hs hδ
  -- the energy
  have h1 : Tendsto (fun b : ℝ => ∫⁻ x in {x | b < W.time x}, F.endDensity W.time A x ∂T.volume)
      atTop (𝓝 0) := by
    have hm (b : ℝ) : MeasurableSet {x | b < W.time x} := measurableSet_lt measurable_const hτ
    have h1 := tendsto_measure_iInter_atTop (μ := T.volume.withDensity (F.endDensity W.time A))
      (s := fun b : ℝ => {x | b < W.time x}) (fun b => (hm b).nullMeasurableSet)
      (fun b b' h x (hx : b' < W.time x) => h.trans_lt hx) ⟨0, by
        rw [withDensity_apply _ (hm 0)]
        exact ((setLIntegral_le_lintegral _ _).trans_lt (lintegral_endDensity_lt_top hA hx hs)).ne⟩
    have h2 : ⋂ b : ℝ, {x | b < W.time x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => lt_irrefl (W.time x) (mem_iInter.1 hx (W.time x))
    rw [h2, measure_empty] at h1
    exact h1.congr fun b => withDensity_apply _ (hm b)
  -- the charge
  have h2 : Tendsto (fun b : ℝ => (Real.pi ^ 2)⁻¹ * ∫ x in {x | W.time x ≤ b},
      F.chargeDensity A x ∂T.volume) atTop (𝓝 (F.charge A)) := by
    have hi := integrable_chargeDensity hN hA hx hs
    have h1 : ⋃ b : ℝ, {x | W.time x ≤ b} = univ :=
      iUnion_eq_univ_iff.2 fun x => ⟨W.time x, le_refl (W.time x)⟩
    have h2 := tendsto_setIntegral_of_monotone (μ := T.volume) (f := F.chargeDensity A)
      (s := fun b : ℝ => {x | W.time x ≤ b}) (fun b => measurableSet_le hτ measurable_const)
      (fun b b' h x hx => hx.trans h) (h1 ▸ hi.integrableOn)
    rw [h1, setIntegral_univ] at h2
    exact h2.const_mul _
  obtain ⟨b, h3, h4, h5, h6⟩ := ((eventually_ge_atTop c).and ((eventually_ge_atTop R).and
    (((h1.comp (tendsto_atTop_add_const_right _ (-r) tendsto_id)).eventually_le_const
      (ENNReal.ofReal_pos.2 hδ)).and (Metric.tendsto_nhds.1 h2 δ hδ)))).exists
  refine ⟨b, h3, fun k s hs => hR k s (h4.trans hs), h5, ?_⟩
  rw [abs_sub_comm]
  exact h6.le

end FurtherProofs.Orbifold.QuaternionBundle.Ends
