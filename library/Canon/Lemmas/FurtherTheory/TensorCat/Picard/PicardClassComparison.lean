/-
The Picard 2-group of a non-degenerate braided fusion category and its Picard categorical group.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidComparison

/-!
# The Picard 2-group of a non-degenerate braided fusion category

`TensorCat.picardClass` is defined for a braided fusion category with trivial Müger centre.  It is
the Picard 2-group that every braided fusion category has, and it describes the categorical group of
the invertible module categories.

## Main results

* `TensorCat.picardClass_eq_picardTwoGroup`: the two Picard 2-groups agree.
* `TensorCat.nonempty_groupPresentation_picardClass_iff`: the Picard categorical group.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory FurtherTheory

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

/-- **The Picard 2-group of a non-degenerate category** is the one it has as a braided fusion
category. -/
theorem picardClass_eq_picardTwoGroup : picardClass k C hC = Published5.picardTwoGroup k C :=
  rfl

/-- **The invertible module categories form the Picard categorical group**: the 2-group describes a
monoidal category exactly when this is monoidally equivalent to the groupoid of the invertible
module categories, in which a morphism is a module equivalence up to isomorphism. -/
theorem nonempty_groupPresentation_picardClass_iff {P : Type*} [Category P] [MonoidalCategory P] :
    Nonempty ((picardClass k C hC).GroupPresentation P) ↔
      ∃ e : P ≌ PicardGroupoid k C, Nonempty e.functor.Monoidal :=
  nonempty_presentation_iff

end TensorCat

end
