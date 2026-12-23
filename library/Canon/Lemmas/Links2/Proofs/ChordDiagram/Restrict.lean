import Canon.Lemmas.Links2.Proofs.ChordDiagram.ChordWord
import Canon.Other.Proofs.FiniteType.Deframing
import Canon.Published2.ChordWord.Restrict

/-!
# Subdiagrams of chord diagrams

## Main results

* `Published2.Links.ChordWord.wordEquiv_subWord`
-/

namespace Published2.Links.ChordWord

/-- **The subdiagrams agree**: for every skeleton and every set of chords, the words of the diagram
that consists of these chords are the official ones. -/
theorem wordEquiv_subWord {X : Canon.FiniteType.Skeleton} {α : Type*} [DecidableEq α]
    (w : Canon.FiniteType.ChordWord X α) (J : Finset α) :
    wordEquiv X J (w.subWord J) = (wordEquiv X α w).restrict J :=
  rfl

end Published2.Links.ChordWord
