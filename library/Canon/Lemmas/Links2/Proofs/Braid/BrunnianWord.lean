import Canon.Bridge.Proofs.Knot.BrunnianBox
import Canon.Published2.Braid.BrunnianWord

/-!
# Words of the Brunnian braids

The two versions of the word of the Brunnian tangle with `n + 2` strands have the same letters.

## Main results

* `Published2.Links.Braid.brunnianWord_eq`
-/

namespace Published2.Links.Braid

/-- **The words of the Brunnian tangles agree.** For every `n` the two words
`Published2.Braid.brunnianWord` and `Canon.BraidWord.brunnianWord` are equal, letter by letter. -/
theorem brunnianWord_eq (n : ℕ) :
    Published2.Braid.brunnianWord n = Canon.BraidWord.brunnianWord n :=
  Knot.IsGoussarovMove.brunnianWord_eq n

end Published2.Links.Braid
