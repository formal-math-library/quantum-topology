/-
The augmentation polynomial and the mirror curve of the figure-eight knot.
-/
import Canon.Published2.SymmetricHomfly.FigureEight
import Canon.Published3.KnotContact.SmallKnots
import Mathlib.Tactic.LinearCombination

/-!
# The augmentation polynomial of the figure-eight knot

`Published3.eval_figureEightAugmentation`: it is the mirror curve of the knot in the coordinates of
knot contact homology, up to a monomial.
-/

namespace Published3

/-- The augmentation polynomial of the figure-eight knot at `λ`, `μ` and `V` is `λ³ V²` times the
value of the mirror curve with the parameter `V` at `1 / (λ V)` and `μ`. -/
theorem eval_figureEightAugmentation {R : Type*} [CommRing R] {α l V : R} (h : α * (l * V) = 1)
    (m : R) :
    MvPolynomial.eval ![l, m, V] (figureEightAugmentation R) = l ^ 3 * V ^ 2 *
      ((Published2.SymmetricHomfly.figureEightCurve V).eval (Polynomial.C α)).eval m := by
  simp only [figureEightAugmentation, Published2.SymmetricHomfly.figureEightCurve, map_add, map_sub,
    map_mul, map_pow, map_neg, map_one, map_ofNat, MvPolynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.cons_val]
  linear_combination -(V * l ^ 2 * (-1 + 2 * m - 2 * V ^ 2 * m ^ 4 + V ^ 2 * m ^ 5) +
    l * (1 - 2 * V * m + 2 * V ^ 2 * m ^ 4 - V ^ 3 * m ^ 5) * (α * (l * V) + 1) +
    V * (-m ^ 2 + m ^ 3) * ((α * (l * V)) ^ 2 + α * (l * V) + 1)) * h

end Published3
