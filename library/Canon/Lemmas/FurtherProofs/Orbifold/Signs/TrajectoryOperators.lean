/-
The linearised equation along a trajectory over an orbifold, as an operator with slice terms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LinePairs
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Operator

/-!
# The linearised equation along a trajectory

The linearised equation at a trajectory on a cylinder is an operator `d/dt + D₀ + b t` whose terms
of order zero are those of the perturbed Hessians along the trajectory.  Its limits are those of the
critical connections at the ends.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.operator_eq_line`: the linearised equation.
* `FurtherProofs.Orbifold.SliceDatum.operator_mem_lines`: **its limits**.
-/

open scoped Manifold BoundedContinuousFunction Quaternion
open Manifold Module Filter
open FurtherProofs.InstantonKnot (pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The linearised equation along a path** has the terms of the Hessians. -/
theorem operator_eq_line (ha : N.bundle.IsConnectionPath a)
    (hA : N.bundle.cylinder.theory.IsField (pathForm a)) {b : ℝ →ᵇ N.ZeroTerm}
    (hb : ∀ t, b t = N.term.limitTerm (ha.isConnection t)) :
    N.operator (pathForm a) = N.line b := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  refine (operator_eq hA hC).trans (ContinuousLinearMap.ext fun K => (toPairs N.frame).injective
    ((SliceTerm.toPairs_sliceDeriv ha hA.1 (fun _ => rfl) (fun _ => rfl) hA.2 hC
      (h0 := N.bundle.isConnection_zero.1) (fun t u => ?_) K).trans (toPairs_line b K).symm))
  rw [hb, SliceTerm.limitTerm_coe, QuaternionBundle.hessian_eq_operator]
  rfl

/-- **The limits of the linearised equation** along a trajectory. -/
theorem operator_mem_lines {X Y : {B // N.term.IsCritical B}} (hE : finrank ℝ E = 3)
    (h : N.term.IsTrajectory X.1 Y.1 a) : N.operator (pathForm a) ∈
      N.lines (-1) (N.term.limitTerm Y.2.1) (N.term.limitTerm X.2.1) := by
  have ha := h.isFlowLine.isConnectionPath
  obtain ⟨b, hb, h0, h1⟩ := h.exists_limitTerm hE ha.isConnection X.2.1 Y.2.1
  have h2 (t : ℝ) : b (-t) = b (-1 * t) := congrArg b (neg_one_mul t).symm
  exact ⟨b, (h1.comp tendsto_neg_atBot_atTop).congr h2, (h0.comp tendsto_neg_atTop_atBot).congr h2,
    operator_eq_line ha (isField_pathForm hE h) hb⟩

end FurtherProofs.Orbifold.SliceDatum
