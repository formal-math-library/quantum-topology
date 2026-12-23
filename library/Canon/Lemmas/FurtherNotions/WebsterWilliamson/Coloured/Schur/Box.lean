import Mathlib.Order.Fin.Basic

/-!
# Partitions in a rectangle

## Main definition

* `WebsterWilliamson.Schur.Box n c`: the partitions with `n` parts up to `c - n`.
-/

namespace WebsterWilliamson.Schur

/-- The partitions with `n` parts up to `c - n`. -/
abbrev Box (n c : ℕ) : Type :=
  {b : Fin n → Fin (c - n + 1) // Antitone b}

end WebsterWilliamson.Schur
