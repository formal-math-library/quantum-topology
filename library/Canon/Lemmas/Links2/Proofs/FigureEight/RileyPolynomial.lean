/-
Riley's equation for the figure-eight knot.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Holonomy
import Canon.Published2.FigureEightGroup
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Riley's equation for the figure-eight knot

The proofs deform the holonomy of the figure-eight knot complement by an eigenvalue `m` of the
meridians and a parameter `u` that solve Riley's equation.  This says that `u` is a root of the
official Riley polynomial of `m`; the proofs ask in addition that `u` is not zero.

## Main results

* `Published2.Links.FigureEight.isRiley_iff`: the solutions of Riley's equation.
-/

open Canon.UpperHalfSpace3.FigureEight (Parameters)
open Published2.FigureEightGroup

namespace Published2.Links.FigureEight

/-- Two numbers solve Riley's equation exactly when the eigenvalue is not zero and the parameter is
a nonzero root of the official Riley polynomial. -/
theorem isRiley_iff (P : Parameters) :
    P.IsRiley ↔ P.root ≠ 0 ∧
      ∃ h : P.eigen ≠ 0, (rileyPolynomial (Units.mk0 P.eigen h)).IsRoot P.root := by
  have key : ∀ h : P.eigen ≠ 0, (rileyPolynomial (Units.mk0 P.eigen h)).eval P.root =
      P.root ^ 2 - P.coefficient * P.root + P.coefficient := fun h => by
    simp [rileyPolynomial, Parameters.coefficient]
    ring
  constructor
  · rintro ⟨hm, hu, h⟩
    exact ⟨hu, hm, (key hm).trans h⟩
  · rintro ⟨hu, hm, h⟩
    exact ⟨hm, hu, (key hm).symm.trans h⟩

end Published2.Links.FigureEight
