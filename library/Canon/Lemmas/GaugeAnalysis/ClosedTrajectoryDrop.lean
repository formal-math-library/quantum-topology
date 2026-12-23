/-
The Chern-Simons functional drops strictly along a trajectory that is not constant.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation

/-!
# Trajectories go down

A trajectory of the perturbed Chern-Simons functional can be translated in time, and unless it is
constant at both its ends the functional is strictly smaller at its end at `+∞` than at its end
at `-∞`.  In particular no trajectory runs from a connection to itself but the constant one, and
no trajectory can be reversed.

## Main results

* `GaugeAnalysis.Closed.isFlowLine_add_time`: translations.
* `GaugeAnalysis.Closed.chernSimons_lt_of_isFlowLine`: the strict drop without perturbation.
* `GaugeAnalysis.Closed.perturbedChernSimons_lt_of_isFlowLine`: the same for every perturbation.
* `GaugeAnalysis.Closed.not_isFlowLine_reverse`: the direction of the flow.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace GaugeAnalysis.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {α β : Form M} {A : ℝ → Form M}

omit [T2Space M] in
/-- **Every translate of a trajectory is a trajectory with the same ends**, and only those
translates: a path is a trajectory as soon as one of its translates is. -/
theorem isFlowLine_add_time (hα : IsConnection α) (hβ : IsConnection β) (c : ℝ) :
    IsFlowLine P π α β (fun t => A (t + c)) ↔ IsFlowLine P π α β A :=
  ⟨fun h => by simpa using isFlowLine_translate h hα hβ (-c),
    fun h => isFlowLine_translate h hα hβ c⟩

/-- A trajectory whose ends have one value of the functional is constant at both ends. -/
theorem eq_ends_of_perturbedChernSimons_eq (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β)
    (heq : perturbedChernSimons P π α = perturbedChernSimons P π β) (t : ℝ) :
    A t = α ∧ A t = β := by
  have hconst : ∀ a x s, A s a x = A t a x := fun a x s =>
    is_const_of_deriv_eq_zero ((contDiff_time (h.2.1 a) x).differentiable (by simp))
      (fun r => congrFun (congrFun (eq_of_perturbedChernSimons_eq h hα hβ heq r) a) x) s t
  refine ⟨funext fun a => funext fun x => ?_, funext fun a => funext fun x => ?_⟩
  · exact tendsto_nhds_unique tendsto_const_nhds
      ((tendsto_ends_of_isFlowLine h a x).1.congr (hconst a x))
  · exact tendsto_nhds_unique tendsto_const_nhds
      ((tendsto_ends_of_isFlowLine h a x).2.congr (hconst a x))

/-- **Along a trajectory that is not constant the perturbed functional drops strictly.** -/
theorem perturbedChernSimons_lt_of_isFlowLine (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hne : ∃ t, A t ≠ α) :
    perturbedChernSimons P π β < perturbedChernSimons P π α :=
  (perturbedChernSimons_le_of_isFlowLine h hα hβ).lt_of_ne fun heq =>
    hne.elim fun t ht => ht (eq_ends_of_perturbedChernSimons_eq h hα hβ heq.symm t).1

omit [T2Space M] [CompactSpace M] in
/-- Without perturbation the perturbed functional is the Chern-Simons functional. -/
theorem perturbedChernSimons_zero (B : Form M) :
    perturbedChernSimons P P.zero B = chernSimons e B := by
  simp [perturbedChernSimons, PerturbationFamily.eval, PerturbationFamily.zero]

/-- **Without perturbation the Chern-Simons functional drops strictly** along a trajectory that is
not constant. -/
theorem chernSimons_lt_of_isFlowLine (h : IsFlowLine P P.zero α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hne : ∃ t, A t ≠ α) : chernSimons e β < chernSimons e α := by
  simpa [perturbedChernSimons_zero] using perturbedChernSimons_lt_of_isFlowLine h hα hβ hne

/-- **The only trajectory from a connection to itself is the constant one.** -/
theorem eq_const_of_isFlowLine_self (h : IsFlowLine P π α α A) (hα : IsConnection α) :
    A = fun _ => α :=
  funext fun t => (eq_ends_of_perturbedChernSimons_eq h hα hα rfl t).1

/-- **Trajectories cannot be reversed**: if there is a trajectory from `α` to another connection
`β`, there is none from `β` to `α`. -/
theorem not_isFlowLine_reverse (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hne : α ≠ β) (B : ℝ → Form M) : ¬ IsFlowLine P π β α B := fun hB =>
  hne <| by
    have heq := le_antisymm (perturbedChernSimons_le_of_isFlowLine hB hβ hα)
      (perturbedChernSimons_le_of_isFlowLine h hα hβ)
    have h' := eq_ends_of_perturbedChernSimons_eq h hα hβ heq 0
    exact h'.1.symm.trans h'.2

end GaugeAnalysis.Closed

end
