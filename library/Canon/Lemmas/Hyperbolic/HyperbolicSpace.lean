/-
Hyperbolic space of every dimension: rigidity of isometries and contractibility.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry

/-!
# Hyperbolic space of every dimension

Hyperbolic space `Hyperbolic.Space d` is a point for `d = 0` and the upper half-space `Uⁿ⁺¹`
with its hyperbolic distance for `d = n + 1`. This file extends two facts about the upper
half-space to every dimension.

## Main results

* `Hyperbolic.Space.eq_of_eqOn_of_isOpen`: two isometries of hyperbolic space that agree on a
  nonempty open set are equal.
* `Hyperbolic.Space.instContractibleSpace`: hyperbolic space is contractible.
-/

noncomputable section

namespace Hyperbolic.Space

/-- Hyperbolic space of dimension 0 has only one point. -/
instance instSubsingletonZero : Subsingleton (Space 0) :=
  inferInstanceAs (Subsingleton Unit)

/-- Two isometries of hyperbolic space that agree on a nonempty open set are equal. -/
theorem eq_of_eqOn_of_isOpen {d : ℕ} (g h : Space d ≃ᵢ Space d) {U : Set (Space d)}
    (hU : IsOpen U) (hne : U.Nonempty) (hgh : ∀ x ∈ U, g x = h x) : g = h := by
  cases d with
  | zero => exact IsometryEquiv.ext fun x => Subsingleton.elim _ _
  | succ n => exact HalfSpaceModel.eq_of_eqOn_of_isOpen g h hU hne hgh

/-- Hyperbolic space is contractible. -/
instance instContractibleSpace (d : ℕ) : ContractibleSpace (Space d) := by
  cases d with
  | zero => exact inferInstanceAs (ContractibleSpace Unit)
  | succ n => exact inferInstanceAs (ContractibleSpace (HalfSpaceModel n))

end Hyperbolic.Space

end
