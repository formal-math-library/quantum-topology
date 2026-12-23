import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# Finite groups in exact sequences
-/

namespace CategoryTheory

/-- In an exact sequence of groups the middle one is finite if its neighbours are. -/
theorem finite_of_ker_le_range {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C] [Finite A]
    [Finite C] {f : A →+ B} {g : B →+ C} (h : g.ker ≤ f.range) : Finite B :=
  have := Fintype.ofFinite A
  have := Fintype.ofFinite C
  @Finite.of_fintype _ (AddGroup.fintypeOfKerLeRange f g h)

end CategoryTheory
