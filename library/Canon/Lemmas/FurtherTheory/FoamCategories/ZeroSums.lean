/-
Finite formal sums of zero objects.
-/
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.PUnit

/-!
# Finite formal sums of zero objects

A preadditive category in which every object is zero, the empty one for instance, becomes trivial
once finite direct sums are added.
-/

open CategoryTheory

namespace FurtherTheory

/-- The category of finite sums of objects of a preadditive category is trivial when all those
objects are zero, also when there is none. -/
theorem nonempty_mat_equiv {D : Type*} [Category* D] [Preadditive D]
    (h : ∀ X : D, Limits.IsZero X) : Nonempty (Mat_ D ≌ Discrete PUnit.{1}) :=
  (equiv_punit_iff_unique _).2 ⟨⟨⟨PEmpty, PEmpty.elim⟩⟩, fun _ _ =>
    ⟨⟨⟨0⟩, fun _ => funext fun _ => funext fun _ => (h _).eq_of_src _ _⟩⟩⟩

end FurtherTheory
