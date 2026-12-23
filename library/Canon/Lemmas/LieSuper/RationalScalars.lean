import Mathlib.Algebra.CharP.Algebra

/-!
# Fields over the rational numbers have characteristic zero

The weight systems of Lie superalgebras are defined over a field of characteristic zero, while
the space of closed Jacobi diagrams is taken over the rational numbers, so that the field is an
algebra over `ℚ`. Such a field has characteristic zero; the tests of the weight systems use this
as an instance of low priority.
-/

namespace LieSuperalgebraB

/-- A field that is an algebra over the rational numbers has characteristic zero. -/
instance (priority := low) charZero_of_algebraRat {K : Type*} [Field K] [Algebra ℚ K] :
    CharZero K :=
  charZero_of_injective_algebraMap (algebraMap ℚ K).injective

end LieSuperalgebraB
