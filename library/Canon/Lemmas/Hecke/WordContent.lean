/-
The content of a word.
-/
import Canon.Lemmas.Hecke.TensorRep

/-!
# The content of a word

The content of a word is the number of occurrences of each letter
(`HeckeAlgebraB.TensorRep.wordContent`). In the language of weights, the words of one content
span a weight space of the space of words on which the Hecke algebra acts.
-/

namespace HeckeAlgebraB

namespace TensorRep

variable {I : Type*} [DecidableEq I] {n : ℕ}

/-- The content of a word: the number of occurrences of each letter. -/
def wordContent (w : Fin n → I) (a : I) : ℕ :=
  (Finset.univ.filter fun i => w i = a).card

end TensorRep

end HeckeAlgebraB
