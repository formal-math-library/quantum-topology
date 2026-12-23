import Canon.Lemmas.HigherCat.IteratedSpans.Basic

/-!
# Iterated spans of pointed spaces

A pointed space is a map of spaces with a contractible source.  Forgetting the points, the iterated
spans of pointed spaces lie over the iterated spans of spaces.

## Main definitions

* `HigherCat.spaceSpans n`: the iterated spans of spaces.
* `HigherCat.pointedSpans n`: the iterated spans of pointed spaces.
* `HigherCat.forgetPoint n`: the symmetric monoidal functor that forgets the points.
-/

open CategoryTheory

namespace HigherCat

noncomputable section

/-- The symmetric monoidal `(∞, n)`-category of iterated spans of spaces. -/
abbrev spaceSpans (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{1} n :=
  spans n (∅ : Set (Fin 1))

/-- The symmetric monoidal `(∞, n)`-category of iterated spans of pointed spaces, that is of maps of
spaces with contractible source. -/
abbrev pointedSpans (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{1} n :=
  spans n ({0} : Set (Fin 2))

/-- The symmetric monoidal functor that forgets the points. -/
def forgetPoint (n : ℕ) : pointedSpans n ⟶ spaceSpans n :=
  spansMap n ((Functor.const (Fin 1)).obj (1 : Fin 2)) fun _ h => h.elim

end

end HigherCat
