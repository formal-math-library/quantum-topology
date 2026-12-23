/-
The linear field near a non-degenerate critical point: that of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Published2.Morse.GradientLike

/-!
# The standard linear field

In suitable coordinates a gradient-like vector field of a Morse function is, near a critical point
of index `k`, the linear field that changes the sign of the first `k` coordinates.  The proofs have
a name of their own for this field.

## Main results

* `Published.Links.Morse.rateMap_eq_standardField`: the two fields are equal.
-/

namespace Published.Links.Morse

/-- `Canon.rateMap` is `Published2.Morse.standardField`: for every dimension `n` and every index `k`
they are the same vector field on `ℝⁿ`. -/
theorem rateMap_eq_standardField (n k : ℕ) :
    Canon.rateMap (n := n) k = Published2.Morse.standardField k := by
  ext x i
  simp only [Canon.rateMap, Canon.morseSign, Published2.Morse.standardField]
  split_ifs <;> simp

end Published.Links.Morse
