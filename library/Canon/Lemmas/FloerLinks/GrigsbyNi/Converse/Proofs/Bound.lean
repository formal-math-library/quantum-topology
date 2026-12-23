/-
Lemmas only: presentations from the two signed halves of a start bound the double grading.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.Reversed

/-!
# The converse bound from the two halves

Let a link have a layered presentation from a start of count `c` and its reverse one from a start
of count `c'`, so that twice the double gradings are twice the numbers of components less twice
the counts, and let `c + c' = 2 χ` with `-χ ≤ a`.  As reversal keeps the double grading, every
layered presentation of the link has double grading at most `a + l`.

## Main results

* `FloerLinks.Detection.LayeredPresentation.doubleGrading_le_of_halves`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- **The converse bound from the two halves.** -/
theorem LayeredPresentation.doubleGrading_le_of_halves {c c' : ℚ} {χ : ℤ} {a : ℕ}
    (hsum : c + c' = 2 * χ) (hχ : -χ ≤ a)
    (hpos : ∃ Q : LayeredPresentation L, (2 * Q.doubleGrading : ℚ) = 2 * l - 2 * c)
    (hneg : ∃ Q : LayeredPresentation L.reverse, (2 * Q.doubleGrading : ℚ) = 2 * l - 2 * c')
    (P : LayeredPresentation L) : P.doubleGrading ≤ a + l := by
  obtain ⟨Q, hQ⟩ := hpos
  obtain ⟨Q', hQ'⟩ := hneg
  rw [Q.doubleGrading_reverse Q'] at hQ'
  rw [← Q.doubleGrading_congr P] at *
  have e : ((Q.doubleGrading : ℤ) : ℚ) = ((l - χ : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective e
  omega

end FloerLinks.Detection

end
