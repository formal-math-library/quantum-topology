/-
The two definitions of a maximal category of boundary conditions agree.
-/
import Canon.Lemmas.FurtherNotions.OpenClosed.MaximalBoundary
import Canon.FurtherNotions.Agreement.MaximalBoundary

/-!
# Maximal categories of boundary conditions: agreement

Moore and Segal call the category of boundary conditions of an open-closed theory maximal when every
object of every enlargement is isomorphic to an object that was there before. The predicate
`OpenClosed.BoundaryTheory.IsMaximal` asks besides for a zero object, finite direct sums and split
idempotents. Both say the same.

## Main statements

* `FurtherNotions.isMaximal_iff_isMaximalBoundary`: the two predicates are equivalent.
-/

open CategoryTheory OpenClosed

universe u v u₁ w

namespace FurtherNotions

variable {k : Type u₁} [Field k] {C : CommFrobeniusAlgebra.{u₁, w} k} {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B]

/-- **Agreement of the definitions of maximality.**  A category of boundary conditions is maximal in
the sense of `OpenClosed.BoundaryTheory.IsMaximal` exactly when it is maximal in the sense of
`FurtherNotions.IsMaximalBoundary`.  The first predicate asks for direct sums, split idempotents and the
absence of proper enlargements, the second for the last of these only. -/
theorem isMaximal_iff_isMaximalBoundary (T : BoundaryTheory C B) :
    T.IsMaximal ↔ IsMaximalBoundary T :=
  (BoundaryMaximal.isMaximal_iff T).trans
    ⟨fun h B' _ _ _ T' F _ _ _ _ hF => (h B' T' F hF).mem_essImage,
      fun h B' _ _ _ T' F _ _ _ _ hF => ⟨h B' T' F hF⟩⟩

end FurtherNotions
