/-
The integral sawtooth function of the proofs and the official sawtooth function.
-/
import Canon.Lemmas.Montesinos.Turning.Frame
import Canon.Published3.NumberTheory.DedekindRademacherSum

/-!
# The sawtooth function with integral values

The proofs on fibred boundaries use a sawtooth function of integers with period `α`.  For positive
`α` it is the official one at the quotient by `α`, multiplied by `2 α`.

## Main results

* `Published2.Links.Sawtooth.sawtooth_eq`: the two functions agree up to this scaling.
* `Published2.Links.Sawtooth.sawtooth_zero`: the excluded value `α = 0`.
-/

namespace Published2.Links.Sawtooth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- For `α ≥ 1` the sawtooth function of the proofs with period `α` at `m` is `2 α` times the
official sawtooth function at `m / α`. -/
theorem sawtooth_eq {α : ℕ} (hα : 0 < α) (m : ℤ) :
    (FibredBoundary.sawtooth α m : K) = 2 * α * Published3.sawtooth ((m : K) / α) := by
  have hα' : (α : K) ≠ 0 := Nat.cast_ne_zero.2 hα.ne'
  rw [FibredBoundary.sawtooth, Published3.sawtooth, Int.sawtooth,
    Int.fract_div_intCast_eq_div_intCast_mod]
  by_cases h : m % α = 0
  · simp [h]
  · rw [if_neg h, if_neg (div_ne_zero (Int.cast_ne_zero.2 h) hα')]
    push_cast
    field_simp

/-- For `α = 0` the function of the proofs is not periodic: it doubles its argument. -/
theorem sawtooth_zero (m : ℤ) : FibredBoundary.sawtooth 0 m = 2 * m := by
  unfold FibredBoundary.sawtooth
  split_ifs with h
  · simp_all
  · simp

end Published2.Links.Sawtooth
