/-
The words of discs for the two directions of the boundary.
-/
import Canon.KnotContact.ConormalDGA

/-!
# Words of discs

The negative chords of a disc are listed up the real line, and the moduli spaces run the boundary
down it.  So each disc has two words.

## Main definitions

* `ComplementaryLemmas.lineWord D`: the word up the real line.
* `ComplementaryLemmas.boundaryWord D`: the word `q₁ ⋯ q_k` in the order of the boundary.
-/

open KnotContact

noncomputable section

namespace ComplementaryLemmas

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The word of the negative chords of a disc up the real line. -/
def lineWord (D : ConeDisc K J) : FreeAlgebra Coefficient (ReebChord K) :=
  (List.ofFn fun i => FreeAlgebra.ι Coefficient (D.negative i)).prod

/-- The word `q₁ ⋯ q_k` of the negative chords of a disc in the order of the boundary, which runs
down the real line. -/
def boundaryWord (D : ConeDisc K J) : FreeAlgebra Coefficient (ReebChord K) :=
  ((List.ofFn D.negative).reverse.map (FreeAlgebra.ι Coefficient)).prod

theorem lineWord_eq_prod (D : ConeDisc K J) :
    lineWord D = ((List.ofFn D.negative).map (FreeAlgebra.ι Coefficient)).prod := by
  rw [lineWord, List.map_ofFn]
  rfl

/-- Discs that are the same have the same word. -/
theorem lineWord_eq_of_isSame {D E : ConeDisc K J} (h : D.IsSame E) : lineWord E = lineWord D := by
  obtain ⟨_, _, _, _, _, hn, _, hi, _⟩ := h
  rw [lineWord, lineWord, List.ofFn_congr hn.symm]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
    congrArg (FreeAlgebra.ι Coefficient) (hi i).1))

end ComplementaryLemmas
