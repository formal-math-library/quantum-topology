/-
Local identities for Kauffman state sums.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Local identities for Kauffman state sums

Model-free identities for the state sum `StateSum.stateSum c = ∑ S, T ^ (n - 2 |S|) * δ ^ (c S)`
of `Canon.Lemmas.StateSum.Extreme`, where `S` runs over the sets of crossings of a diagram (the
crossings that get the `B`-smoothing) and `c S` is the number of circles of the state `S`.

A local change of a diagram touches a few crossings; the other crossings are the image of an
embedding `e : C' ↪ C` of the crossings of the smaller diagram.  The lemmas below turn information
on the circle counts of the local states into identities between state sums.
-/

namespace FurtherProofs.RationalSurgery.StateSum

open Finset

variable {C C' : Type*} [Fintype C] [DecidableEq C] [Fintype C']

/-! ### Splitting a sum over all sets of crossings -/

/-! ### The state sum as a sum over local states -/

/-! ### Sums over the subsets of a set with one, two or three elements -/

/-! ### Powers of the variable -/

/-! ### First properties of the state sum -/

/-! ### Expansion at one crossing -/

/-! ### A bigon -/

/-! ### A triangle -/

/-- The circle counts of the eight local states at a triangle with corners `x`, `y`, `z`.
The flags `tx ty tz` say at which corners the smoothing joins the two ends that lie on the sides
of the triangle (it cuts the corner off).  If all three corners are cut off the triangle is a
circle of its own and the outside is closed as in `Pc`; if two are, the outside is closed as in
`Pc` again; if exactly one is, as in `Qx`, `Qy`, `Qz`; if none is, as in `Ps`. -/
def triangleCount (Pc Ps Qx Qy Qz : Finset C → ℕ) (tx ty tz : Bool) (S : Finset C) : ℕ :=
  match tx, ty, tz with
  | true, true, true => Pc S + 1
  | true, true, false => Pc S
  | true, false, true => Pc S
  | false, true, true => Pc S
  | true, false, false => Qx S
  | false, true, false => Qy S
  | false, false, true => Qz S
  | false, false, false => Ps S

end FurtherProofs.RationalSurgery.StateSum
