/-
Contexts of a functional on words and quotients of a series: the versions of the proofs and the
official ones.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.WordAlgebra
import Canon.Published2.WordSeries.HankelSpace

/-!
# The Hankel space of a bounded functional on words

A functional on words of the proofs, `Canon.Kontsevich.BoundedWordMap`, is a series in noncommuting
letters with complex coefficients that has no long words.  Its contexts are the right quotients of
this series, their span is its Hankel space, and to put a letter between the argument and the
context is the action of the letter.  The official notions allow any series over any ring.

## Main statements

* `Published2.Links.BoundedWordMap.context_eq`
* `Published2.Links.BoundedWordMap.space_eq`
* `Published2.Links.BoundedWordMap.prepend_eq`
-/

namespace Published2.Links.BoundedWordMap

open Canon.Kontsevich Published2.WordSeries

variable {L V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ} (σ : BoundedWordMap L V m)

/-- **The context of a word is the right quotient of the series by the word**, for every bounded
functional and every word. -/
theorem context_eq (w : List L) : σ.context w = rightQuotient σ.toFun w :=
  rfl

/-- **The space of contexts is the Hankel space of the series.** -/
theorem space_eq : σ.Space = hankelSpace ℂ σ.toFun :=
  rfl

/-- **The operator that puts a letter between the argument and the context is the action of the
letter on the Hankel space.** -/
theorem prepend_eq (l : L) : σ.prepend l = letterAction ℂ σ.toFun l :=
  rfl

end Published2.Links.BoundedWordMap
