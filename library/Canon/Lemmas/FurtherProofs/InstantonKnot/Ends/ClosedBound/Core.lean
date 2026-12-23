/-
Bounds for pairs of a section and a one-form on a closed three-manifold.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Symbol

/-!
# The symbol in the directions of the slices

* `FurtherProofs.InstantonKnot.valueSymbol_succ`: the symbol of `(d*, d⁺)` in the directions of
  the slices.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

section Symbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The symbol of `(d*, d⁺)` in the directions of the slices.** -/
theorem valueSymbol_succ [FiniteDimensional ℝ V] (i : Fin 3)
    (q : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    valueSymbol V i.succ (consForm 3 V q) = consForm 3 V (hessianSymbol V i q) := by
  refine PiLp.ext fun j => ?_
  rw [valueSymbol_apply, Fin.sum_univ_four]
  refine Fin.cases ?_ (fun j => ?_) j
  · show _ = q.snd i
    fin_cases i <;> simp [symbolMatrix] <;> rfl
  · show _ = if j = i then -q.fst else if j = i + 1 then -q.snd (i + 2) else q.snd (i + 1)
    fin_cases i <;> fin_cases j <;> simp [symbolMatrix] <;> rfl

end Symbol

end FurtherProofs.InstantonKnot
