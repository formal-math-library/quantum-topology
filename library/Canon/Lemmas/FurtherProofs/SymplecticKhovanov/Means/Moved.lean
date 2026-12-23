/-
Conditions on means moved in time.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Smooth

/-!
# Conditions moved in time

Conditions on the mean of a map of the strip can be put at another time.

## Main definitions and results

* `SeidelSmith.MeanCondition.moved`: the moved conditions.
* `SeidelSmith.MeanCondition.value_moved`, `SeidelSmith.MeanCondition.slope_moved`: their means.
-/

open Set MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (h : MeanCondition d X k) (a : ℝ)

/-- The conditions put later by the time `a`. -/
def moved : MeanCondition d X k where
  card := h.card
  support := (· + (0, a)) '' h.support
  weight := h.weight.map (MeasurableEquiv.addRight (0, a))
  source := {p | (p.1 - (0, a), p.2) ∈ h.source}
  toFun p := h.toFun (p.1 - (0, a), p.2)
  coeff q := h.coeff (q - (0, a))
  isCompact_support := h.isCompact_support.image (by fun_prop)
  support_subset := by
    rintro _ ⟨q, hq, rfl⟩
    have := (h.support_subset hq).1
    exact ⟨by simpa using this, mem_univ _⟩
  weight_univ_lt_top := by
    rw [MeasurableEquiv.map_apply]
    exact h.weight_univ_lt_top
  weight_compl_support := by
    rw [MeasurableEquiv.map_apply]
    exact measure_mono_null (fun q hq hqs => hq ⟨q, hqs, rfl⟩) h.weight_compl_support
  isOpen_source := h.isOpen_source.preimage (by fun_prop)
  contMDiffOn_toFun := h.contMDiffOn_toFun.comp
    (((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn fun _ hp => hp
  surjective_mfderiv p hp := h.surjective_mfderiv _ hp
  continuous_coeff := h.continuous_coeff.comp (by fun_prop)

/-- The moved conditions are defined where the conditions are defined at the map moved back. -/
theorem isDefinedAt_moved {u : ℝ × ℝ → X} :
    (h.moved a).IsDefinedAt u ↔ h.IsDefinedAt fun q => u (q + (0, a)) := by
  refine ⟨fun hu q hq => ?_, ?_⟩
  · have := hu _ ⟨q, hq, rfl⟩
    simpa [moved] using this
  · rintro hu _ ⟨q, hq, rfl⟩
    simpa [moved] using hu q hq

/-- The mean of the moved conditions. -/
theorem value_moved (u : ℝ × ℝ → X) : (h.moved a).value u = h.value fun q => u (q + (0, a)) := by
  rw [value, value, moved, integral_map_equiv]
  simp

/-- The derivative of the mean of the moved conditions. -/
theorem slope_moved (u : ℝ × ℝ → X) (v : ℝ × ℝ → Fin d → ℂ) :
    (h.moved a).slope u v = h.slope (fun q => u (q + (0, a))) fun q => v (q + (0, a)) := by
  refine (integral_map_equiv _ _).trans (integral_congr_ae (.of_forall fun q => ?_))
  show h.coeff (q + (0, a) - (0, a)) (h.form (q + (0, a) - (0, a)) (u (q + (0, a)))
    (v (q + (0, a)))) = _
  rw [add_sub_cancel_right]

/-- The mean at a translated disc is that of the moved conditions. -/
theorem value_translate (w : C(Metric.closedBall (0 : ℂ) 1, X)) :
    h.value (stripForm (translate a w)) = (h.moved a).value (stripForm w) := by
  rw [value_moved]
  refine h.value_congr fun q hq => ?_
  rw [Continuation.stripForm_translate a w
    ⟨Ioo_subset_Icc_self (h.support_subset hq).1, mem_univ _⟩]
  simp [Prod.add_def]

end SeidelSmith.MeanCondition
