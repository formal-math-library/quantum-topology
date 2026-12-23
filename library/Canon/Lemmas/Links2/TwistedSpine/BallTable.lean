/-
The chains on the discs of a spine of the ball.
-/
import Canon.Lemmas.TuraevViro.GluingExamples
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.FinCases

/-!
# A spine of the ball

One ideal tetrahedron with its sides glued in two pairs is a ball.  Its dual spine has one vertex,
two loops and two discs.

* `Published2.TwistedSpine.ballChain x y`: the coefficients of a chain on the two discs.
-/

open TuraevViro.GluedTetrahedra

namespace Published2.TwistedSpine

variable {V : Type*} [AddCommGroup V]

/-- The coefficients of a chain on the two discs, with the value `x` at the sheet `(0, 1)` and `y`
at the sheet `(0, 2)`. -/
def ballChain (x y : V) (_ : Unit) (b d : Fin 4) : V :=
  ![![0, x, y, y], ![-x, 0, -y, -y], ![-y, y, 0, y], ![-y, y, -y, 0]] b d

theorem ballChain_self (x y : V) (t : Unit) (b : Fin 4) : ballChain x y t b b = 0 := by
  fin_cases b <;> rfl

theorem ballChain_symm (x y : V) (t : Unit) (b d : Fin 4) :
    ballChain x y t d b = -ballChain x y t b d := by
  fin_cases b <;> fin_cases d <;> first | rfl | exact neg_zero.symm | exact (neg_neg _).symm

/-- The coefficients are carried from each sheet to the next one. -/
theorem ballChain_glue (x y : V) (f : Fin 2) (b : Fin 4) :
    ballChain x y () (SphereCusp.side (f, true)).2 (SphereCusp.perm f b) =
      ballChain x y () b (SphereCusp.side (f, false)).2 := by
  fin_cases f <;> fin_cases b <;> rfl

/-- Every vector is a coefficient at every sheet. -/
theorem exists_ballChain (t : Unit) {b d : Fin 4} (h : b ≠ d) (v : V) :
    ∃ x y : V, ballChain x y t b d = v := by
  fin_cases b <;> fin_cases d <;>
    first
    | exact absurd rfl h
    | exact ⟨v, 0, rfl⟩
    | exact ⟨0, v, rfl⟩
    | exact ⟨-v, 0, neg_neg v⟩
    | exact ⟨0, -v, neg_neg v⟩

end Published2.TwistedSpine
