/-
The states of the diagram of `J` that carry the cycles of Hayden and Sundberg.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Lemmas.LinkPoly.JonesTableNat

/-!
# The cycles that tell the two discs apart

Hayden and Sundberg tell the discs apart by a smoothing of the diagram of `J` whose circles are
labelled by `1` and `x`.  Every `0`-smoothing joins two different circles labelled `x`, so the
labelled smoothing is a cycle of the Khovanov complex, and so does one of the two bands, so the map
of its disc vanishes there; the other band cuts a circle into two.

## Main results

* `FurtherNotions.HaydenSundberg.exists_cycleState`: such a smoothing exists for either band.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace FurtherNotions.HaydenSundberg

open Diagram Knot.HaydenSundberg

/-- The crossings with a `1`-smoothing in the two states. -/
def cycleState : Fin 2 → Fin 17 → Bool :=
  ![fun c => c ∈ [1, 3, 4, 9, 12, 15, 16], fun c => c ∈ [2, 3, 5, 7, 8, 13, 16]]

/-- The circles of the two states, by the numbers of the darts. -/
def circleTable : Fin 2 → List (Fin 6) :=
  ![[1, 1, 2, 2, 3, 2, 2, 3, 3, 3, 4, 4, 0, 3, 3, 0, 3, 4, 4, 3, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 4, 4,
      5, 5, 2, 2, 2, 1, 1, 2, 4, 4, 3, 3, 5, 5, 3, 3, 2, 3, 3, 2, 3, 3, 2, 2, 2, 2, 3, 3, 3, 5, 5,
      3, 0, 3, 3, 0],
    [1, 1, 2, 2, 3, 3, 4, 4, 1, 4, 4, 1, 0, 1, 1, 0, 5, 5, 4, 4, 4, 1, 1, 4, 4, 4, 1, 1, 5, 1, 1, 5,
      2, 1, 1, 2, 1, 1, 4, 4, 4, 4, 3, 3, 1, 1, 5, 5, 1, 1, 2, 2, 3, 4, 4, 3, 1, 1, 4, 4, 1, 1, 2,
      2, 0, 1, 1, 0]]

/-- The circle through a dart. -/
def circleOf (i : Fin 2) (x : Fin 17 × ZMod 4) : Fin 6 := (circleTable i).getD (PD.dartNumber x) 0

/-- Each of the two smoothings has six circles. -/
theorem numCircles_cycleState (i : Fin 2) : knotCode.1.numCircles (cycleState i) = 6 := by
  have key : ∀ (s : knotPD.State) (τ : ℕ → ℕ),
      (∀ d, PD.dartNumber (knotPD.smooth s (knotPD.edge d)) = τ (PD.dartNumber d)) →
      knotPD.numCircles s = leastCount τ 68 68 / 2 := fun s τ h => by
    rw [PD.numCircles, PD.numCycles_eq_cyclesOf, PD.cyclesOf_eq_leastCount]
    · rfl
    · exact h
  revert i
  exact Fin.forall_fin_two.2 ⟨(key _ (fun j => ([
      20, 38, 48, 34, 42, 54, 22, 58, 65, 24, 40, 31, 64, 28, 63, 67, 46, 30, 41, 59, 37, 1, 57, 5,
      52, 8, 51, 39, 47, 14, 10, 18, 61, 45, 56, 2, 26, 0, 21, 55, 17, 11, 53, 7, 32, 62, 29, 19,
      27, 66, 60, 3, 43, 25, 36, 6, 23, 35, 16, 4, 13, 44, 33, 49, 12, 50, 9,
      15] : List ℕ).getD j 0)
      (by decide +kernel)).trans (by decide +kernel), (key _ (fun j => ([
      22, 36, 50, 32, 42, 52, 20, 58, 65, 24, 40, 29, 64, 30, 61, 67, 46, 28, 41, 59, 39, 1, 57, 7,
      54, 10, 49, 37, 47, 14, 8, 16, 63, 45, 56, 2, 26, 0, 23, 53, 19, 9, 55, 5, 34, 60, 31, 17,
      27, 66, 62, 3, 43, 25, 38, 4, 21, 33, 18, 6, 13, 44, 35, 51, 12, 48, 11,
      15] : List ℕ).getD j 0)
      (by decide +kernel)).trans (by decide +kernel)⟩

/-- **The cycle that one disc kills.**  A state with seven `1`-smoothings has six circles; the
circle `0` is labelled `1` and the others `x`.  Every `0`-smoothing joins two different circles
labelled `x`, and so does the band number `i`, while the other band cuts a circle into two. -/
theorem exists_cycleState (i : Fin 2) :
    ∃ (s : Fin 17 → Bool) (l : Fin 17 × ZMod 4 → Fin 6),
      (Finset.univ.filter fun c => s c = true).card = 7 ∧ knotCode.1.numCircles s = 6 ∧
      Function.Surjective l ∧ (∀ x, l (knotArcs x.1 x.2) = l x ∧ l (knotPD.smooth s x) = l x) ∧
      (∀ c, s c = false → l (c, 0) ≠ l (c, 2) ∧ l (c, 0) ≠ 0 ∧ l (c, 2) ≠ 0) ∧
      (l (bandDarts i 0) ≠ l (bandDarts i 2) ∧ l (bandDarts i 0) ≠ 0 ∧ l (bandDarts i 2) ≠ 0) ∧
      l (bandDarts (1 - i) 0) = l (bandDarts (1 - i) 2) := by
  refine ⟨cycleState i, circleOf i, ?_, numCircles_cycleState i, ?_⟩
  · revert i
    decide +kernel
  · revert i
    unfold Function.Surjective
    decide +kernel

end FurtherNotions.HaydenSundberg

end
