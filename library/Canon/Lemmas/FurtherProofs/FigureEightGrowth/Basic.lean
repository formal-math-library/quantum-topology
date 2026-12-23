import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The coloured Jones values of the figure-eight knot at roots of unity

At the root of unity `exp (2πi/r)` Habiro's formula for the coloured Jones polynomials of the
figure-eight knot is a finite sum of products of real numbers.  This file names these values and
the sums of their powers that give the invariants of the zero surgeries on the connected sums of
figure-eight knots.

## Main definitions

* `FurtherProofs.FigureEight.jonesValue`: the coloured Jones value of the figure-eight knot.
* `FurtherProofs.FigureEight.powerSum`: the weighted sum of the powers of these values.
-/

namespace FurtherProofs.FigureEight

/-- The value at `exp (2πi/r)` of the normalised coloured Jones polynomial of the figure-eight
knot in the colour of dimension `l`, by Habiro's formula. -/
noncomputable def jonesValue (r l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range l, ∏ j ∈ Finset.range k,
    (2 * Real.cos (2 * Real.pi * l / r) - 2 * Real.cos (2 * Real.pi * (j + 1 : ℕ) / r))

/-- The sum over the colours of the `p`-th powers of the coloured Jones values of the figure-eight
knot, with the squares of the sines of the unknot as weights. -/
noncomputable def powerSum (p r : ℕ) : ℝ :=
  ∑ l ∈ Finset.range r, Real.sin (Real.pi * l / r) ^ 2 * jonesValue r l ^ p

end FurtherProofs.FigureEight
