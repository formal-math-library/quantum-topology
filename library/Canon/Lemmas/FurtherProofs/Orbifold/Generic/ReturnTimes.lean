/-
Times whose values are rarely taken at other times.
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Times whose values are rarely taken again

A function of a time and a point has, at almost every time, values which are rarely taken again at
other times, provided that its derivative in time vanishes at no point then: each value is taken
with a derivative other than zero at countably many times only.

## Main result

* `FurtherProofs.Orbifold.ae_exists_integral_volume_le`
-/

open Set MeasureTheory Filter Topology

namespace FurtherProofs.Orbifold

/-- **At almost every time, the values are rarely taken again**: if the derivatives in time at the
time `s` are not zero over `B`, then the part of `B` where a function is close at the time `t` to
its value at the time `s` is small on average over the times `t` of a compact set. -/
theorem ae_exists_integral_volume_le {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} {φ : ℝ × Y → ℝ} (hφ : Continuous φ)
    {B : Set Y} (hB : MeasurableSet B) (hB' : μ B ≠ ⊤) {K : Set ℝ} (hK : IsCompact K) :
    ∀ᵐ s, (∀ y ∈ B, deriv (fun t => φ (t, y)) s ≠ 0) → ∀ ε > 0, ∃ ρ > 0,
      ∫ t in K, μ.real {y ∈ B | |φ (t, y) - φ (s, y)| ≤ ρ} ≤ ε := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hB'.lt_top⟩
  set ν := (volume.restrict K).prod (μ.restrict B)
  -- a value is taken with a derivative other than zero at countably many times
  have h1 (p : ℝ × Y) : ∀ᵐ s, φ p = φ (s, p.2) → deriv (fun t => φ (t, p.2)) s = 0 := by
    refine measure_mono_null (fun s hs => ?_) ((countable_setOfPred_isolated_right_within
      (s := {s | φ (s, p.2) = φ p})).measure_zero volume)
    obtain ⟨hs, hs'⟩ := Classical.not_imp.1 hs
    refine ⟨hs.symm, empty_mem_iff_bot.1 ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono s (fun z hz => ne_of_gt hz.2)
      ((differentiableAt_of_deriv_ne_zero hs').hasDerivAt.eventually_ne (c := φ p) hs')]
      with z hz hz' using hz' hz.1
  have h2 : ∀ᵐ s, ∀ᵐ p ∂ν, φ p = φ (s, p.2) → deriv (fun t => φ (t, p.2)) s = 0 :=
    (Measure.ae_ae_comm ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).imp
      (measurableSet_eq_fun ((measurable_deriv_with_param (f := fun y t => φ (t, y))
        (by fun_prop)).comp (f := fun x : ℝ × ℝ × Y => (x.2.2, x.1)) (by fun_prop))
        measurable_const))).2 (ae_of_all _ h1)
  filter_upwards [h2] with s hs h ε hε
  -- so the points and times at which the value at `s` is taken form a null set
  let S (n : ℕ) : Set (ℝ × Y) := {p | |φ p - φ (s, p.2)| ≤ 1 / (n + 1)}
  have hS n : MeasurableSet (S n) := measurableSet_le (by fun_prop) measurable_const
  have h3 : ν (⋂ n, S n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hs, Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hB)]
      with p hp hpB hpS
    exact h _ hpB (hp (sub_eq_zero.1 (abs_nonpos_iff.1
      (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat (mem_iInter.1 hpS)))))
  obtain ⟨n, hn⟩ := ((h3 ▸ tendsto_measure_iInter_atTop (fun n => (hS n).nullMeasurableSet)
    (fun m n h => ofPred_subset_ofPred.2 fun p hp => hp.trans (Nat.one_div_le_one_div h))
    ⟨0, measure_ne_top ν _⟩).eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨1 / (n + 1), Nat.one_div_pos_of_nat, ?_⟩
  calc ∫ t in K, μ.real {y ∈ B | |φ (t, y) - φ (s, y)| ≤ 1 / (n + 1)}
      = ∫ t in K, ((μ.restrict B) (Prod.mk t ⁻¹' S n)).toReal := by
        simp only [Measure.restrict_apply' hB, inter_comm _ B]; rfl
    _ = (ν (S n)).toReal := by
        rw [integral_toReal (measurable_measure_prodMk_left (hS n)).aemeasurable
          (ae_of_all _ fun t => measure_lt_top _ _), Measure.prod_apply (hS n)]
    _ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hn.le

end FurtherProofs.Orbifold
