/-
Concentration of bounded families of measures along ultrafilters.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Concentration of measures

A family of measures with bounded total mass is considered along an ultrafilter.

## Main results

* `FurtherProofs.PropertyP.exists_forall_measure_sdiff_le`: decreasing sets lose little mass after
  some index.
* `FurtherProofs.PropertyP.finite_concentration`: the mass concentrates at finitely many points.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter

namespace FurtherProofs.PropertyP

variable {κ X : Type*} [MeasurableSpace X] {l : Ultrafilter κ} {μ : κ → Measure X} {C : ℝ≥0}
  {ε : ℝ≥0∞}

/-- **Decreasing sets** lose little mass after some index. -/
theorem exists_forall_measure_sdiff_le (hC : ∀ᶠ n in l, μ n univ ≤ C) {S : ℕ → Set X}
    (hS : Antitone S) (hSm : ∀ k, MeasurableSet (S k)) (hε : 0 < ε) :
    ∃ k₀, ∀ k, ∀ᶠ n in l, μ n (S k₀ \ S k) ≤ ε := by
  set m : ℕ → ℝ≥0∞ := fun k => (l.map fun n => μ n (S k)).lim with hm
  have hlim : ∀ k, Tendsto (fun n => μ n (S k)) l (𝓝 (m k)) := fun k =>
    (l.map fun n => μ n (S k)).le_nhds_lim
  have hmC : ∀ k, m k ≤ C := fun k =>
    le_of_tendsto (hlim k) (hC.mono fun n hn => (measure_mono (subset_univ _)).trans hn)
  have hma : Antitone m := fun i j hij =>
    le_of_tendsto_of_tendsto' (hlim j) (hlim i) fun n => measure_mono (hS hij)
  have hmt : ∀ k, m k ≠ ⊤ := fun k => ((hmC k).trans_lt ENNReal.coe_lt_top).ne
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, m k₀ < (⨅ k, m k) + ε := by
    refine iInf_lt_iff.1 (ENNReal.lt_add_right (ne_top_of_le_ne_top (hmt 0) (iInf_le m 0)) hε.ne')
  refine ⟨k₀, fun k => ?_⟩
  rcases le_total k k₀ with hk | hk
  · rw [sdiff_eq_empty.2 (hS hk)]
    simp
  · have h1 : m k₀ - m k < ε := by
      refine ENNReal.sub_lt_of_lt_add (hma hk) (hk₀.trans_le ?_)
      rw [add_comm]
      gcongr
      exact iInf_le m k
    filter_upwards [hC, (ENNReal.Tendsto.sub (hlim k₀) (hlim k) (.inl (hmt k₀))).eventually
      (gt_mem_nhds h1)] with n hn hn'
    rw [measure_sdiff (hS hk) (hSm k).nullMeasurableSet
      (((measure_mono (subset_univ _)).trans hn).trans_lt ENNReal.coe_lt_top).ne]
    exact hn'.le

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- **Small annuli** about a point carry little mass. -/
theorem exists_nhds_forall_measure_sdiff_le [FirstCountableTopology X]
    (hC : ∀ᶠ n in l, μ n univ ≤ C) (x : X) (hε : 0 < ε) :
    ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l, μ n (V \ W) ≤ ε := by
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨k₀, hk₀⟩ := exists_forall_measure_sdiff_le hC (S := fun k => interior (U k))
    (fun i j hij => interior_mono (hU.antitone hij)) (fun k => isOpen_interior.measurableSet) hε
  refine ⟨interior (U k₀), interior_mem_nhds.2 (hU.mem k₀), fun W hW => ?_⟩
  obtain ⟨k, hk⟩ := hU.mem_iff.1 hW
  exact (hk₀ k).mono fun n hn => (measure_mono (sdiff_subset_sdiff_right
    (interior_subset.trans hk))).trans hn

/-- **The mass concentrates at finitely many points.** -/
theorem finite_concentration [T2Space X] (hC : ∀ᶠ n in l, μ n univ ≤ C) (hε : 0 < ε) :
    {x | ∀ V ∈ 𝓝 x, ¬ ∀ᶠ n in l, μ n V ≤ ε}.Finite := by
  by_contra hS
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (C : ℝ≥0∞) < N * ε :=
    ENNReal.exists_nat_mul_gt hε.ne' ENNReal.coe_ne_top
  obtain ⟨t, htS, htN⟩ := (not_finite.1 hS).exists_subset_card_eq N
  obtain ⟨V, hV, hVd⟩ := t.finite_toSet.t2_separation
  have h1 : ∀ᶠ n in l, ∀ x ∈ t, ε < μ n (V x) := by
    refine (eventually_all_finset t).2 fun x hx => ?_
    refine (Ultrafilter.eventually_not.2 (htS hx (V x) ((hV x).2.mem_nhds (hV x).1))).mono ?_
    exact fun n hn => not_le.1 hn
  obtain ⟨n, hn, hnC⟩ := (h1.and hC).exists
  refine hN.not_ge ?_
  calc N * ε = ∑ x ∈ t, ε := by rw [Finset.sum_const, htN, nsmul_eq_mul]
    _ ≤ ∑ x ∈ t, μ n (V x) := Finset.sum_le_sum fun x hx => (hn x hx).le
    _ = μ n (⋃ x ∈ t, V x) :=
        (measure_biUnion_finset hVd fun x _ => (hV x).2.measurableSet).symm
    _ ≤ C := (measure_mono (subset_univ _)).trans hnC

end FurtherProofs.PropertyP
