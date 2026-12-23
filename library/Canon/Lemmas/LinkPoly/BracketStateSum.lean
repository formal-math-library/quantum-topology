/-
The Kauffman bracket as a sum over the sets of crossings with the `B`-smoothing.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.StateSum.Extreme

/-!
# The Kauffman bracket as a sum over sets of crossings

The states of a diagram correspond to the sets `S` of crossings that get the `B`-smoothing, and
in these terms the Kauffman bracket is the sum of `T ^ (n - 2 |S|) * (-T ^ 2 - T ^ (-2)) ^ c(S)`,
where `n` is the number of crossings and `c(S)` the number of circles of the state.  This puts the
bracket in the form to which the degree estimates of `Canon.Lemmas.StateSum.Extreme` apply.

* `LinkPoly.stateOf`, `LinkPoly.stateEquiv`: the state with a given set of `B`-smoothed crossings.
* `LinkPoly.kauffmanBracket_eq_stateSum`: the bracket as such a sum.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The state of a diagram in which exactly the crossings of `S` get the `B`-smoothing. -/
def stateOf (D : PD) (S : Finset D.Crossing) : D.State := fun c => decide (c ∈ S)

/-- The states of a diagram correspond to the sets of crossings with the `B`-smoothing. -/
def stateEquiv (D : PD) : D.State ≃ Finset D.Crossing where
  toFun s := Finset.univ.filter fun c => s c = true
  invFun S := stateOf D S
  left_inv s := by
    funext c
    simp [stateOf]
  right_inv S := by
    ext c
    simp [stateOf]

/-- The state with no `B`-smoothed crossing is the all-`A` state. -/
theorem stateOf_empty (D : PD) : stateOf D ∅ = fun _ => false := by
  funext c
  simp [stateOf]

/-- The state with all crossings `B`-smoothed is the all-`B` state. -/
theorem stateOf_univ (D : PD) : stateOf D Finset.univ = fun _ => true := by
  funext c
  simp [stateOf]

/-- The inverse of the variable `T`, as a unit of the ring of Laurent polynomials. -/
theorem inv_unit_T :
    (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [IsUnit.unit_spec, ← T_add]
  simp

/-- The Kauffman bracket as a sum over the sets of `B`-smoothed crossings. -/
theorem kauffmanBracket_eq_stateSum (D : PD) :
    kauffmanBracket D = StateSum.stateSum fun S => D.numCircles (stateOf D S) := by
  rw [kauffmanBracket, bracketAt, StateSum.stateSum, ← (stateEquiv D).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : stateOf D (stateEquiv D s) = s := (stateEquiv D).left_inv s
  rw [hs, inv_unit_T, IsUnit.unit_spec, T_pow, T_pow, T_pow, T_pow, ← T_add, StateSum.loopValue]
  have hcard : (Finset.univ.filter fun c => s c = false).card +
      (Finset.univ.filter fun c => s c = true).card = Fintype.card D.Crossing := by
    rw [← Finset.card_univ (α := D.Crossing)]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
      (p := fun c => s c = false)
    simpa [add_comm] using this
  congr 2
  simp only [stateEquiv, Equiv.coe_fn_mk]
  push_cast [← hcard]
  ring

end LinkPoly
