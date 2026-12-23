import Canon.Lemmas.GaussDiagram.Goussarov.Word
import Canon.Published.GaussDiagram.GaussWord

/-!
# The letters of Gauss words

A letter of a Gauss word is a tail, a head or the end of a chord, with a name and a sign.  In
`Published.GaussDiagram.Letter` these are three constructors; in `GaussWord.Pt` the kind is a value
of `Option Bool`.  We translate one into the other.

## Main definitions

* `Published.Links.GaussWord.letterEquiv`: the bijection between the letters, which keeps the names;
  `Published.Links.GaussWord.kind_letterEquiv_opposite` and
  `Published.Links.GaussWord.sign_letterEquiv_opposite` describe the opposite letter.
-/

namespace Published.Links.GaussWord

open Published.GaussDiagram

/-- The letters `Published.GaussDiagram.Letter` with names in the natural numbers are the points
`GaussWord.Pt`: a head has the kind `some true`, a tail the kind `some false` and the end of a chord
the kind `none`. -/
@[simps apply]
def letterEquiv : Letter ℕ ≃ _root_.GaussWord.Pt where
  toFun
    | .tail a s => ⟨a, some false, s⟩
    | .head a s => ⟨a, some true, s⟩
    | .chordEnd a s => ⟨a, none, s⟩
  invFun
    | ⟨a, some false, s⟩ => .tail a s
    | ⟨a, some true, s⟩ => .head a s
    | ⟨a, none, s⟩ => .chordEnd a s
  left_inv p := by cases p <;> rfl
  right_inv p := by obtain ⟨a, _ | _ | _, s⟩ := p <;> rfl

/-- The translation of letters keeps the name. -/
@[simp]
theorem name_letterEquiv (p : Letter ℕ) : (letterEquiv p).name = p.name := by
  cases p <;> rfl

/-- The opposite letter has the same name. -/
@[simp]
theorem name_letterEquiv_opposite (p : Letter ℕ) :
    (letterEquiv p.opposite).name = (letterEquiv p).name := by
  cases p <;> rfl

/-- The opposite letter is at the other end of the arrow, or at an end of the chord. -/
@[simp]
theorem kind_letterEquiv_opposite (p : Letter ℕ) :
    (letterEquiv p.opposite).kind = (letterEquiv p).kind.map (!·) := by
  cases p <;> rfl

/-- The opposite letter has the same sign. -/
@[simp]
theorem sign_letterEquiv_opposite (p : Letter ℕ) :
    (letterEquiv p.opposite).sign = (letterEquiv p).sign := by
  cases p <;> rfl

/-- The tails are the letters of the kind `some false`. -/
theorem isTail_iff (p : Letter ℕ) : p.isTail ↔ (letterEquiv p).kind = some false := by
  cases p <;> simp [Letter.isTail, letterEquiv]

/-- The ends of chords are the letters of the kind `none`. -/
theorem isChordEnd_iff (p : Letter ℕ) : p.isChordEnd ↔ (letterEquiv p).kind = none := by
  cases p <;> simp [Letter.isChordEnd, letterEquiv]

end Published.Links.GaussWord
