/-
The tail of a function in a Lebesgue space.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The tail of a function in a Lebesgue space

The size of a function in a Lebesgue space on the set where `s ≥ r` tends to zero for large `r`.

* `FurtherProofs.PropertyP.tendsto_eLpNorm_indicator_le`: the tail of a function.
-/

open scoped ENNReal Topology
open MeasureTheory Set Filter

namespace FurtherProofs.PropertyP

/-- **The tail of a function** in a Lebesgue space. -/
theorem tendsto_eLpNorm_indicator_le {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {f : X → V} {s : X → ℝ} {p : ℝ≥0∞} (hs : Measurable s) (hp : p ≠ 0)
    (hp' : p ≠ ⊤) (hf : MemLp f p μ) :
    Tendsto (fun r => eLpNorm ({y | r ≤ s y}.indicator f) p μ) atTop (𝓝 0) := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hm : ∀ r, MeasurableSet {y | r ≤ s y} := fun r => measurableSet_le measurable_const hs
  have h1 : Tendsto (fun r => ∫⁻ y, ‖{y | r ≤ s y}.indicator f y‖ₑ ^ p.toReal ∂μ) atTop
      (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun y => ‖f y‖ₑ ^ p.toReal)
      (Eventually.of_forall fun r => (hf.1.indicator (hm r)).enorm.pow_const _)
      (Eventually.of_forall fun r => ae_of_all _ fun y =>
        ENNReal.rpow_le_rpow (enorm_indicator_le_enorm_self _ _) h0.le)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp hp' hf.2).ne (ae_of_all _ fun y => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (s y)] with r hr
    rw [indicator_of_notMem (by exact not_le.2 hr), enorm_zero, ENNReal.zero_rpow_of_pos h0]
  rw [lintegral_zero] at h1
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 h0)] at h2
  refine (h2.comp h1).congr fun r => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
  rfl

end FurtherProofs.PropertyP
