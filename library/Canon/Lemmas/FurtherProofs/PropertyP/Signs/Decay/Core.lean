/-
Multiplication by decaying fields as a limit of operators of finite rank.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Functions of class `L^p` are small outside compact sets

* `FurtherProofs.PropertyP.exists_isCompact_eLpNorm_compl_le`: a function of class `L^p` is small
  outside a compact set.
-/

open scoped ENNReal NNReal  Topology
open MeasureTheory Set  Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function of class `L^p` is small outside a compact set. -/
theorem exists_isCompact_eLpNorm_compl_le {X F : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {f : X → F} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp0 : p ≠ 0) (hp : p ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ eLpNorm f p (μ.restrict Kᶜ) ≤ ε := by
  set g : X → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ p.toReal
  have hr := ENNReal.toReal_pos hp0 hp
  have hm : ∀ n, MeasurableSet (compactCovering X n)ᶜ := fun n =>
    (isCompact_compactCovering X n).measurableSet.compl
  have h1 : Tendsto (fun n => ∫⁻ x in (compactCovering X n)ᶜ, g x ∂μ) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := μ.withDensity g)
      (fun n => (hm n).nullMeasurableSet)
      (fun m n h => compl_subset_compl.2 (compactCovering_subset X h)) ⟨0, ?_⟩
    · rw [← compl_iUnion, iUnion_compactCovering, compl_univ, measure_empty] at h2
      exact h2.congr fun n => withDensity_apply _ (hm n)
    · rw [withDensity_apply _ (hm 0)]
      exact ((setLIntegral_le_lintegral _ _).trans_lt
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp hf.2)).ne
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp h1
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hr)] at h2
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const hε).exists
  refine ⟨_, isCompact_compactCovering X n, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  exact hn.le

end FurtherProofs.PropertyP
