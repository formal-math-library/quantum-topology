import Canon.Diagram.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Front data on a link diagram code

The code of a desingularized front keeps the following data of the front, read along the
coordinate `x`.  At every crossing the over strand has the more negative slope, so it leaves to
the lower right; the crossings are numbered by increasing `x`; every arc has the number of cusps
on it, and the components without crossings have a total number of cusps.  These data satisfy
three laws: the number of cusps on an arc is odd exactly when it leaves both crossings on the same
side; an arc without cusps that leaves a crossing to the right ends at a later crossing; a
component without crossings has at least two cusps.  The vanishing of Khovanov homology below
minus half the number of cusps uses nothing else about fronts.

## Main definitions

* `Diagram.PD.FrontData D`: such data on the code `D`.
* `Diagram.PD.FrontData.totalWeight`: twice the number of cusps.
-/

namespace Diagram.PD

/-- Data of a front on a diagram code: the lower right dart of every crossing, the number of cusps
on every arc and the total number of cusps on the components without crossings. -/
structure FrontData (D : PD) where
  /-- The dart that leaves the crossing to the lower right. -/
  lowerRight : D.Crossing → ZMod 4
  /-- The strand to the lower right is the overcrossing. -/
  isOver_lowerRight : ∀ c, D.isOver (c, lowerRight c) = true
  /-- The number of cusps on the arc at a dart. -/
  weight : D.Dart → ℕ
  /-- The two ends of an arc see the same cusps. -/
  weight_edge : ∀ d, weight (D.edge d) = weight d
  /-- The number of cusps on the components without crossings. -/
  loopWeight : ℕ
  /-- A component without crossings has at least two cusps. -/
  two_mul_loops_le : 2 * D.loops ≤ loopWeight
  /-- An arc turns an odd number of times exactly when it leaves both of its crossings on the same
  side. -/
  odd_weight_iff : ∀ d : D.Dart, Odd (weight d) ↔
    ((d.2 = lowerRight d.1 ∨ d.2 = lowerRight d.1 + 1) ↔
      ((D.edge d).2 = lowerRight (D.edge d).1 ∨ (D.edge d).2 = lowerRight (D.edge d).1 + 1))
  /-- An arc without cusps that leaves a crossing to the right ends at a later crossing. -/
  lt_of_weight_eq_zero : ∀ d : D.Dart, (d.2 = lowerRight d.1 ∨ d.2 = lowerRight d.1 + 1) →
    weight d = 0 → d.1 < (D.edge d).1

namespace FrontData

variable {D : PD}

/-- The dart `d` leaves its crossing to the right. -/
def IsRight (F : D.FrontData) (d : D.Dart) : Prop :=
  d.2 = F.lowerRight d.1 ∨ d.2 = F.lowerRight d.1 + 1

instance (F : D.FrontData) : DecidablePred F.IsRight := fun d => by
  unfold IsRight
  infer_instance

/-- Twice the number of cusps: the weights of all darts and twice those of the components without
crossings. -/
def totalWeight (F : D.FrontData) : ℕ :=
  2 * F.loopWeight + ∑ d, F.weight d

end FrontData

end Diagram.PD
