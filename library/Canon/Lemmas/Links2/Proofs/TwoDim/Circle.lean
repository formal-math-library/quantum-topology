import Canon.Bordism.Circle
import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Lemmas.Links2.Proofs.Bordism.Sum
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Port
import Canon.Lemmas.Port.Notions.TQFT.Circle

/-!
# The oriented circle

The circle as a closed oriented manifold of dimension one: the two copies of the proofs and the
official one have the same points, the same charts and the same orientation, the counterclockwise
one.

## Main results

* `Published2.Links.TwoDim.ofOther_circle`: the circle of the proofs is the official circle.
* `Published2.Links.TwoDim.portEquiv_circle`: so is the circle of the second copy.
-/

open scoped Manifold ContDiff
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

namespace Published2.Links.TwoDim

/-- The counterclockwise orientation of the proofs is the official one. -/
theorem ofOther_circleOrientation :
    Manifold.Orientation.ofOther Canon.TQFT.circleOrientation = Surface.circleOrientation :=
  congrArg Manifold.Orientation.ofOther Surface.toOther_circleOrientation.symm

/-- **The circle** of the proofs is the official circle. -/
theorem ofOther_circle : ofOther Canon.TQFT.circle = BordismB.circle :=
  congrArg (fun o => (⟨Circle, o⟩ : BordismB.ClosedOrientedManifold 1)) ofOther_circleOrientation

/-- The closed oriented manifolds of the second copy are the official ones: the points, the charts
and the orientations of the tangent spaces are the same. -/
def portEquiv (m : ℕ) :
    Port.ClosedOrientedManifold m ≃ BordismB.ClosedOrientedManifold m where
  toFun X := ⟨X.carrier, (PortOrientation.equiv (𝓡 m) X.carrier).symm X.orientation⟩
  invFun M := ⟨M.carrier, PortOrientation.equiv (𝓡 m) M.carrier M.orientation⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The counterclockwise orientation of the second copy is the official one. -/
theorem equiv_circleOrientation :
    PortOrientation.equiv (𝓡 1) Circle Surface.circleOrientation = Port.TQFT.circleOrientation := by
  refine (Equiv.eq_symm_apply _).1 (Eq.symm ?_)
  refine Surface.eq_circleOrientation_of_preserves_circleExp ?_
  have h := (PortOrientation.isOrientationPreserving_equiv_iff Manifold3.realLineOrientation
    ((PortOrientation.equiv (𝓡 1) Circle).symm Port.TQFT.circleOrientation) Circle.exp).1
      Port.TQFT.isOrientationPreserving_circleExp
  exact h

/-- **The circle** of the second copy is the official circle. -/
theorem portEquiv_circle : portEquiv 1 Port.TQFT.circle = BordismB.circle :=
  congrArg (fun o => (⟨Circle, o⟩ : BordismB.ClosedOrientedManifold 1))
    ((Equiv.symm_apply_eq _).2 equiv_circleOrientation.symm)

end Published2.Links.TwoDim
