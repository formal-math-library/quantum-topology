/-
The degrees of the resolutions of a drawn braid closure.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylCountChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies

/-!
# Degrees at the resolutions of a drawn braid closure

The two degrees of a resolution of the drawn closure of a braid word are sums over the letters.

## Main results

* `GlFoam.BraidDrawing.stateDegree_diagram`, `GlFoam.BraidDrawing.stateShift_diagram`: the
  degrees.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (N : ℕ) (r : (diagram w).State)

/-- The sign of a letter. -/
theorem crossingSign_diagram (c : Fin w.length) :
    (diagram w).crossingSign c = if (w.get c).2 then 1 else -1 := by
  unfold DrawnDiagram.crossingSign
  rcases h : (w.get c).2 with _ | _
  · exact (if_neg fun h' => Bool.false_ne_true (h.symm.trans ((isPositive_iff w c).1 h'))).trans rfl
  · rw [if_pos ((isPositive_iff w c).2 h)]
    simp

/-- The choice at a letter is whether it gets the thick edge. -/
theorem state_val (c : Fin w.length) : (r c : ℕ) = if wide w r c then 1 else 0 := by
  have h : (r c : ℕ) < min 1 1 + 1 := (r c).isLt
  simp only [wide]
  rcases (by omega : (r c : ℕ) = 0 ∨ (r c : ℕ) = 1) with h0 | h0 <;> simp [h0]

/-- The homological degree of a resolution: the thick edges of negative letters less those of
positive ones. -/
theorem stateDegree_diagram :
    (diagram w).stateDegree r =
      -∑ c : Fin w.length, if wide w r c then (if (w.get c).2 then 1 else -1) else 0 := by
  refine congrArg Neg.neg (Finset.sum_congr rfl fun (c : Fin w.length) _ => ?_)
  rw [crossingSign_diagram, state_val]
  split_ifs <;> simp

/-- The power of `q` of a resolution: the exponent sum of the word times `N - 1`, plus the thick
edges of positive letters, less those of negative ones. -/
theorem stateShift_diagram :
    (diagram w).stateShift N r = ∑ c : Fin w.length,
      (if (w.get c).2 then 1 else -1) * ((N : ℤ) - 1 + if wide w r c then 1 else 0) := by
  refine Finset.sum_congr rfl fun (c : Fin w.length) _ => ?_
  rw [crossingSign_diagram, state_val]
  simp [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, colour_diagram,
    apply_ite Nat.cast]

end BraidDrawing

end GlFoam
