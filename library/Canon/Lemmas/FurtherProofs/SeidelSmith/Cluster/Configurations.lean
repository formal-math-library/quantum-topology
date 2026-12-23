import Canon.Lemmas.SymplecticKhovanov.SymmetricPoints
import Mathlib.Data.Complex.Basic

/-!
# Configurations with a small pair

The second Markov move compares configurations of `2 n` points with those that have two more points
near zero.

## Main definitions

* `SeidelSmith.insertPair z p q`: two more points in the middle of a tuple.
* `SeidelSmith.withPoint i w`: the symmetric points with `-1` moved to `w`.
* `SeidelSmith.passage b`: a way from `-1` to `1 / 2` on one side of zero.
-/

open Function SymplecticKhovanov

noncomputable section

namespace SeidelSmith

variable {n : ℕ}

/-- The tuple `z` with the two points `p` and `q` put into its middle. -/
def insertPair {α : Type*} (z : Fin (2 * n) → α) (p q : α) (k : Fin (2 * (n + 1))) : α :=
  if h : k.val < n then z ⟨k.val, by omega⟩
  else if h₁ : k.val = n then p
  else if h₂ : k.val = n + 1 then q
  else z ⟨k.val - 2, by omega⟩

/-- The symmetric points with the point of index `i` moved to `w`; for the last index `i` on the
left this is the point `-1`. -/
def withPoint (i : Fin n) (w : ℂ) : Fin (2 * n) → ℂ :=
  update (fun k => (symmetricPoints n k : ℂ)) ⟨i.val, by omega⟩ w

/-- The way from `-1` to `1 / 2` that passes zero above if `b` is true, and below otherwise. -/
def passage (b : Bool) (s : ℝ) : ℂ :=
  ⟨-1 + 3 / 2 * s, (if b then 1 else -1) * (s * (1 - s))⟩

end SeidelSmith
