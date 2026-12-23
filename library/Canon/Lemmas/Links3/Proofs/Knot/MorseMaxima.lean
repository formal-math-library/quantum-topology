import Canon.Lemmas.Diagram.CrossinglessDisc
import Canon.Lemmas.Knot.BridgeSum.Coord
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Published3.Knot.MorseMaxima

/-!
# Morse knots with a given number of maxima of the first coordinate

`Knot.BridgeSum.IsCoordMorse` measures the height of a knot by the first coordinate of `ℝ³`, the
official `Published3.IsMorseWithMaxima` by the third.  The cyclic permutation of the coordinates
that makes the first one the third carries one notion to the other.

## Main results

* `Published3.Links.MorseMaxima.isCoordMorse_iff`: the two notions agree.
-/

open scoped Manifold
open Knot Knot.BridgeSum

namespace Published3.Links.MorseMaxima

variable (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The height of the turned knot is the first coordinate of the knot. -/
theorem height_turned (i : Fin 1) :
    (K.mapEquiv (coordShift 2)).height i = fun s => K 0 s 0 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  funext s
  rw [Link.height, Link.mapEquiv_apply, coordShift_apply]
  rfl

/-- **The two notions agree**: the first coordinate is a Morse function with `n` maxima on a knot
exactly when the height is one on the knot turned so that the first coordinate becomes the third. -/
theorem isCoordMorse_iff (n : ℕ) :
    IsCoordMorse K n ↔ IsMorseWithMaxima (K.mapEquiv (coordShift 2)) n := by
  have h : heightMaxima (K.mapEquiv (coordShift 2)) =
      coordShift 2 '' {p | ∃ t, K 0 t = p ∧ IsLocalMax (fun s => K 0 s 0) t} := by
    ext p
    rw [heightMaxima, height_turned]
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact ⟨_, ⟨t, rfl, ht⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl, ht⟩, rfl⟩
      exact ⟨t, rfl, ht⟩
  rw [IsMorseWithMaxima, h, (coordShift 2).injective.encard_image]
  refine and_congr_left fun _ => ⟨fun h i => ?_, fun h => ?_⟩
  · rw [height_turned]
    exact h
  · simpa only [height_turned] using h 0

end Published3.Links.MorseMaxima
