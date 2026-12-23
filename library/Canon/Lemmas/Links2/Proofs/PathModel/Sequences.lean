import Canon.Lemmas.Links2.Proofs.PathModel.StringAlgebra
import Canon.Other.Proofs.Lemmas.Subfactor.PathModel.Algebra

/-!
# The Jones projections of the path model at every length

The path model represents an element of the string algebra of the half-line by its images in all
later levels. The maps between the levels are the official inclusions, and the sequence of a Jones
projection consists of the images of the official Jones projection.

## Main results

* `upHom_levelEquiv`, `projSeq_eq`.
-/

namespace Published2.Links.PathModel

open Canon.PathModel Published2.Paragroup

variable {δ : ℝ}

/-- At every admissible parameter the map of the path model from the walks of length `n` to those of
length `n + 1` is the official inclusion of the levels of the half-line. -/
theorem upHom_levelEquiv (hδ : IsAdmissible δ) (n : ℕ) (x : (stringGraph hδ).Level n) :
    upHom n (levelEquiv hδ n x) = levelEquiv hδ (n + 1) ((stringGraph hδ).incl n x) :=
  (levelEquiv_incl hδ n x).symm

/-- At every admissible parameter the `k`-th Jones projection of the path model has, at each length
`n` from `k + 2` on, the image of the official Jones projection of the half-line as its value. -/
theorem projSeq_eq (hδ : IsAdmissible δ) {k n : ℕ} (h : k + 2 ≤ n) :
    projSeq δ k n =
      levelEquiv hδ n ((stringGraph hδ).inclOfLE h ((stringGraph hδ).jonesProj k)) := by
  induction n, h using Nat.le_induction with
  | base => rw [projSeq, lift_self, StringGraph.inclOfLE_self, StarAlgHom.coe_id, id,
      levelEquiv_jonesProj]
  | succ n h ih => rw [projSeq, lift_succ _ h, ← projSeq, ih, upHom_levelEquiv,
      StringGraph.inclOfLE_succ _ h, StarAlgHom.comp_apply]

end Published2.Links.PathModel
