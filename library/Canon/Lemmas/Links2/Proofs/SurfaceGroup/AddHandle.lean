/-
Adding a handle to a word of a surface group, in the proofs and officially.
-/
import Canon.Lemmas.Port.CharacterVariety.SurfaceRelator.ParameterBound
import Canon.Published2.SurfaceGroup.AddHandle
import Canon.Published2.SurfaceGroup.Handles

/-!
# Adding a handle to a word

The proof on the dimension of the representation varieties of surface groups builds the relator of
a surface of genus `g` one handle at a time: it multiplies a word by the commutator of two new
letters.  This is the official way to add a handle, and the relators built in this way are the
official ones.

## Main results

* `Published2.Links.SurfaceGroup.relator_handleWord_eq_addHandle`: the new word is the official word
  with one more handle.
* `Published2.Links.SurfaceGroup.relator_handleWord_eq`: it is the product of the official word of
  one handle and of the old word.
* `Published2.Links.SurfaceGroup.map_relator_handleWord`: the official word of a list of handles
  with one more handle in front.
* `Published2.Links.SurfaceGroup.map_relator_handleWord_finRange`: from the relator of genus `g` to
  that of genus `g + 1`.
-/

namespace Published2.Links.SurfaceGroup

open Port.CharacterVariety

/-- **Adding a handle.**  For every word `s` the word that the proofs make from it with two new
letters is the official word `Published2.SurfaceGroup.addHandle s`, in the same letters. -/
theorem relator_handleWord_eq_addHandle {τ : Type*} (s : FreeGroup τ) :
    Relator.handleWord s = Published2.SurfaceGroup.addHandle s :=
  rfl

/-- **The word of a handle.**  The word `Port.CharacterVariety.Relator.handleWord s` is the product
of the official word of one handle, in the two new letters, and of the word `s`. -/
theorem relator_handleWord_eq {τ : Type*} (s : FreeGroup τ) :
    Relator.handleWord s =
      FreeGroup.map (fun i : Fin 1 ⊕ Fin 1 => Sum.inl (Sum.elim 0 1 i))
        (Published2.SurfaceGroup.handleWord [0]) * FreeGroup.map Sum.inr s := by
  simp [Relator.handleWord, Published2.SurfaceGroup.handleWord, commutatorElement_def]

/-- The letters of a surface of genus `g` and two new letters are the letters of a surface of genus
`g + 1`, the new ones belonging to the first handle. -/
def handleLetters (g : ℕ) : Fin 2 ⊕ (Fin g ⊕ Fin g) → Fin (g + 1) ⊕ Fin (g + 1) :=
  Sum.elim ![Sum.inl 0, Sum.inr 0] (Sum.map Fin.succ Fin.succ)

/-- **Lists of handles.**  A handle added to the official word of a list of handles gives the
official word of the list with one more handle in front. -/
theorem map_relator_handleWord {g : ℕ} (l : List (Fin g)) :
    FreeGroup.map (handleLetters g) (Relator.handleWord (Published2.SurfaceGroup.handleWord l)) =
      Published2.SurfaceGroup.handleWord (0 :: l.map Fin.succ) := by
  simp [Relator.handleWord, Published2.SurfaceGroup.handleWord, commutatorElement_def,
    handleLetters, map_list_prod, Function.comp_def, mul_assoc]

/-- **Relators.**  A handle added to the official relator of a surface of genus `g` gives that of a
surface of genus `g + 1`. -/
theorem map_relator_handleWord_finRange (g : ℕ) :
    FreeGroup.map (handleLetters g)
        (Relator.handleWord (Published2.SurfaceGroup.handleWord (List.finRange g))) =
      Published2.SurfaceGroup.handleWord (List.finRange (g + 1)) := by
  rw [map_relator_handleWord, List.finRange_succ]

end Published2.Links.SurfaceGroup
