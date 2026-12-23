/-
Products of decorations.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation

/-!
# Products of decorations

The numerator of a coloured foam is multiplicative in its decorations: a foam decorated facet by
facet with products has the product of the two numerators, and a foam decorated with ones has
numerator one.

* `GlFoam.DecoratedFoam.numerator_mk_mul`, `GlFoam.DecoratedFoam.numerator_mk_one`: these rules.
-/

namespace GlFoam.DecoratedFoam

open Triangulation

variable {α : Type} [DecidableEq α] {N : ℕ} (F : Foam α)

/-- The numerator is multiplicative in the decorations. -/
theorem numerator_mk_mul
    (d d' : ∀ f : Facet F.vertex, MvPolynomial.symmetricSubalgebra (Fin (F.thickness f)) ℤ)
    (c : Colouring N F) :
    (DecoratedFoam.mk F (d * d')).numerator c =
      (DecoratedFoam.mk F d).numerator c * (DecoratedFoam.mk F d').numerator c := by
  simp only [numerator, Pi.mul_apply, MulMemClass.coe_mul, map_mul]
  exact Finset.prod_mul_distrib

/-- The numerator of decorations by ones is one. -/
theorem numerator_mk_one (c : Colouring N F) :
    (DecoratedFoam.mk F 1).numerator c = 1 := by
  unfold numerator
  exact Finset.prod_eq_one fun f _ => map_one _

end GlFoam.DecoratedFoam
