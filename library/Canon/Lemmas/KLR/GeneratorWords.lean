import Canon.KLR.TensorProductAlgebra

/-!
# Words of two generators in a free algebra

Over a nontrivial ring, a product of two generators of a free algebra determines the two
generators (`KLR.ι_mul_ι_inj`). It is used to tell apart the words in the generating pieces of
Stendhal diagrams.
-/

namespace KLR

open FreeAlgebra in
/-- Over a nontrivial ring, two products of two generators of a free algebra are equal only when
the factors are the same. -/
theorem ι_mul_ι_inj {R : Type*} {X : Type*} [CommSemiring R] [Nontrivial R] {a b c d : X} :
    ι R a * ι R b = ι R c * ι R d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := congrArg (equivMonoidAlgebraFreeMonoid (R := R) (X := X)) h
    have key : ∀ x y : X, equivMonoidAlgebraFreeMonoid (ι R x * ι R y) =
        MonoidAlgebra.of R (FreeMonoid X) (FreeMonoid.of x * FreeMonoid.of y) := by
      intro x y
      rw [map_mul, map_mul]
      simp [equivMonoidAlgebraFreeMonoid]
    rw [key, key] at h1
    have h2 := MonoidAlgebra.of_injective h1
    have h3 := congrArg FreeMonoid.toList h2
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq, and_true] at h3
    exact h3
  · rintro ⟨rfl, rfl⟩
    rfl

end KLR
