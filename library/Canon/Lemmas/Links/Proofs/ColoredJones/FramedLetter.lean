import Canon.Lemmas.MelvinMorton.FiniteType

/-!
# The operator of a letter of a braid word with the framing correction

The operator of a braid word on a tensor power of a representation of quantum `sl₂` can be corrected
by the framing letter by letter. The operator `ColoredJones.framedLetter` of a letter is the
operator `ColoredJones.braidMatrix` of the word with this letter alone, times the framing factor of
the letter.

## Main result

* `Published.Links.FramedLetter.framedLetter_eq`: the operator of a letter.
-/

open LaurentPolynomial

namespace Published.Links.FramedLetter

/-- **The operator of a letter with the framing correction** is the matrix
`ColoredJones.braidMatrix` of the braid word with a single letter, times `T ^ (N² - 1)` for a
generator and `T ^ (-(N² - 1))` for the inverse of a generator. -/
theorem framedLetter_eq (N m : ℕ) (i : Fin (m - 1)) :
    ColoredJones.framedLetter N m (i, true) =
        (T ((N : ℤ) ^ 2 - 1) : LaurentPolynomial ℤ) • ColoredJones.braidMatrix N m [(i, true)] ∧
      ColoredJones.framedLetter N m (i, false) =
        (T (-((N : ℤ) ^ 2 - 1)) : LaurentPolynomial ℤ) •
          ColoredJones.braidMatrix N m [(i, false)] := by
  constructor
  · simpa [ColoredJones.wordExponent] using ColoredJones.prod_map_framedLetter N m [(i, true)]
  · simpa [ColoredJones.wordExponent] using ColoredJones.prod_map_framedLetter N m [(i, false)]

end Published.Links.FramedLetter
