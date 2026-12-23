/-
Classes of a weight level of the grid complex of a knot.
-/
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Lemmas.Homology.StaircaseCycle
import Canon.Grid.Complex
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Classes of a weight level of the grid complex

For `t` in `[0, 2]` and a marked column `m` of a grid diagram of a knot, a class of weight at most
`s` is a staircase cycle `y j`, `x j` of the grid complex with the variable `U_m` whose total no
power of `U_m` bounds, `y j` being of Maslov grading `2 (j - N)` with
`(t / 2) (A - #U) - j ≤ s - N` at all its monomials, and `x j` of grading one more with
`(t / 2) (A - #U - 1) - j ≤ s - N`.  These are the classes of the subcomplex of level `s` of
`CFK^∞` seen on the grid complex.

## Main definitions

* `Grid.Diagram.HasWeightClass`: some class of weight at most a number exists.

This file contains an auxiliary definition for lemmas only.
-/

open Homology

namespace Grid.Diagram

variable {n : ℕ}

/-- The grid complex of `G`, with the marked column `m`, has a class of weight at most `s` for
`t`. -/
def HasWeightClass (G : Diagram n) (m : Fin n) (t s : ℝ) : Prop :=
  ∃ (N : ℤ) (c : ℕ) (y x : ℕ → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
    IsStaircaseCycle (G.differential (ZMod 2) fun _ => 1)
        (MvPolynomial.X m : MvPolynomial (Fin n) (ZMod 2)) (fun _ => ⊤) (fun _ => ⊤) c y x ∧
      (∀ j : ℕ, y j ∈ G.maslovPiece (ZMod 2) (-2 * N + 2 * j)) ∧
      (∀ j : ℕ, x j ∈ G.maslovPiece (ZMod 2) (-2 * N + 2 * j + 1)) ∧
      (∀ (j : ℕ) z, ∀ a ∈ (y j z).support,
        t / 2 * (((G.totalAlexander z - ∑ i, (a i : ℤ) : ℤ) : ℝ)) - j ≤ s - N) ∧
      (∀ (j : ℕ) z, ∀ a ∈ (x j z).support,
        t / 2 * (((G.totalAlexander z - ∑ i, (a i : ℤ) - 1 : ℤ) : ℝ)) - j ≤ s - N) ∧
      ∀ k : ℕ, (MvPolynomial.X m : MvPolynomial (Fin n) (ZMod 2)) ^ k •
          staircaseTotal (MvPolynomial.X m : MvPolynomial (Fin n) (ZMod 2)) c y ∉
        LinearMap.range (G.differential (ZMod 2) fun _ => 1)

end Grid.Diagram
