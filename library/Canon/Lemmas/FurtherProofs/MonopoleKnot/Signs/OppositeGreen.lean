/-
Green operators of static operators which are read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardCommutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.StaticGreen

/-!
# Opposite Green operators of symmetric terms

If the linearised monopole equations have a symmetric static term, then their adjoint is the same
equation for the other direction of the time. So the adjoint of the opposite Green operator is the
negative of the Green operator.

## Main results

* `FurtherProofs.InstantonKnot.backwardOperator_timeGreen`: static operators.
* `FurtherProofs.MonopoleKnot.SliceDatum.adjoint_oppositeOperator_green`: **the linearised
  monopole equations**.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The derivative of a path which is read backwards. -/
theorem IsTimeDeriv.backward {x x' : SquarePaths H} (h : IsTimeDeriv x x') :
    IsTimeDeriv (backwardPath x) (-backwardPath x') := by
  have h1 : HasDerivAt (fun c => cutPath 1 (-c) x) (-x') 0 := by
    have h1 := HasDerivAt.scomp (h := fun c : ℝ => -c) 0 (g₁ := fun c => cutPath 1 c x)
      (by rwa [neg_zero]) (hasDerivAt_neg 0)
    rwa [neg_one_smul] at h1
  have h2 := (backwardPath (H := H)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt 0 h1
  refine (congrArg (HasDerivAt _ · 0) (map_neg backwardPath x')).mp
    (h2.congr_of_eventuallyEq (.of_forall fun c => ?_))
  exact (backwardPath_cutPath (θ := 1) (fun _ => rfl) (neg_neg c).symm x).symm

variable [CompleteSpace H] {G : H →L[ℝ] H}

/-- **The Green operator of a static operator** which is read backwards is its adjoint. -/
theorem backwardOperator_timeGreen (hG : G.toLinearMap.IsSymmetric) :
    backwardOperator (timeGreen G) = adjoint (timeGreen G) := by
  have hG' : (-G).toLinearMap.IsSymmetric := fun x y => by
    change inner ℝ (-G x) y = inner ℝ x (-G y)
    rw [inner_neg_left, inner_neg_right]
    exact congrArg Neg.neg (hG x y)
  rw [adjoint_timeGreen hG]
  refine ContinuousLinearMap.ext fun f => induction_staticMap hG' (P := fun f =>
    backwardOperator (timeGreen G) f = (-timeGreen (-G)) f)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' hx => ?_) f
  have h1 : backwardPath (x + (-G).compLpL 2 volume x') =
      backwardPath x + G.compLpL 2 volume (-backwardPath x') := by
    rw [map_add, neg_compLpL, map_neg, map_neg, backwardPath_compLpL]
  have h2 : backwardOperator (timeGreen G) (x + (-G).compLpL 2 volume x') =
      G.compLpL 2 volume x := by
    change backwardPath (timeGreen G (backwardPath _)) = _
    rw [h1, timeGreen_apply hG, hx.backward.staticInverse_eq hG, backwardPath_compLpL,
      backwardPath_backwardPath]
  rw [h2, neg_apply, timeGreen_apply hG', hx.staticInverse_eq hG', neg_compLpL, neg_neg]

/-- The adjoint of the opposite Green operator of a static operator. -/
private theorem adjoint_oppositeOperator_eq {R : PathOperator H} (hG : G.toLinearMap.IsSymmetric)
    (h : R = timeGreen G) : adjoint (oppositeOperator R) = -R := by
  rw [h, oppositeOperator, backwardOperator_timeGreen hG, map_neg,
    ContinuousLinearMap.adjoint_adjoint]

end InstantonKnot

open InstantonKnot

/-- **The linearised monopole equations** with a symmetric static term, read backwards. -/
theorem MonopoleKnot.SliceDatum.adjoint_oppositeOperator_green (D : SliceDatum) {β : D.ZeroTerm}
    (hβ : β.toLinearMap.IsSymmetric) (hi : (D.line (.const ℝ β)).IsInvertible) :
    adjoint (oppositeOperator (D.green β)) = -D.green β :=
  (D.exists_green_eq_timeGreen hβ hi).elim fun _ h => adjoint_oppositeOperator_eq h.1 h.2.2.2

end FurtherProofs
