/-
Strands that follow a braid word on half of the circle.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Strands

/-!
# Blocks

Half of the circle is divided into blocks of equal length, and each block holds one letter of a
braid word or none.  The strands rest in the other half, in the blocks without a letter and near the
ends of the others.  At rest they stand one above the other, on an arc that bends away from the
axis, and the two strands of a letter turn about each other between their neighbours.

## Main definitions

* `KnotContact.Thin.Blocks n`: the letters of the blocks.
* `KnotContact.Thin.Blocks.radius`, `KnotContact.Thin.Blocks.height`: the strands.
-/

noncomputable section

namespace KnotContact.Thin

open Braid

variable {n : ℕ}

/-- One letter of a braid word on `n` strands or none for each block. -/
abbrev Blocks (n : ℕ) : Type := List (Option (Fin (n - 1) × Bool))

namespace Blocks

/-- The slot of each strand after the first `j` blocks. -/
def slot (β : Blocks n) (j : ℕ) : Equiv.Perm (Fin n) :=
  strandPerm (β.take j).reduceOption

/-- The place of the strand `k` in the picture plane of the braid at the depth `t`, when a block has
unit depth: the half turn of a letter begins `δ / 3` below the top of its block and takes a third of
the block. -/
def place (δ : ℝ) (β : Blocks n) (k : Fin n) (t : ℝ) : ℂ :=
  match β.getD ⌊t⌋₊ none with
  | none => (β.slot ⌊t⌋₊ k).val
  | some a => halfTurn a (β.slot ⌊t⌋₊ k) (3 * Int.fract t - δ)

/-- The place of the strand `k` at the angle `θ`: the blocks lie between `0` and `π`. -/
def turn (δ : ℝ) (β : Blocks n) (k : Fin n) (θ : ℝ) : ℂ :=
  β.place δ ((β.slot β.length ^ ⌊θ / (2 * Real.pi)⌋) k)
    (2 * β.length * Int.fract (θ / (2 * Real.pi)))

/-- The distance of the strand `k` from the axis. -/
def radius (δ : ℝ) (β : Blocks n) (k : Fin n) (θ : ℝ) : ℝ :=
  n ^ 2 - (β.turn δ k θ).re ^ 2 + (β.turn δ k θ).im

/-- The height of the strand `k`. -/
def height (δ : ℝ) (β : Blocks n) (k : Fin n) (θ : ℝ) : ℝ :=
  -(β.turn δ k θ).re

end Blocks

end KnotContact.Thin
