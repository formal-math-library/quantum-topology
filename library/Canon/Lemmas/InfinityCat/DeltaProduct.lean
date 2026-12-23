/-
The category of multisimplices is the product of copies of the simplex category.
-/
import Canon.InfinityCat.NDelta

/-!
# The category of multisimplices as a product

The category `Δⁿ` is isomorphic to the product of `n` copies of the simplex category.
-/

universe u

open CategoryTheory

namespace InfinityCat

/-- **The category `Δⁿ` is the `n`-fold product of the simplex category**: there are functors both
ways whose composites are the identities. -/
theorem exists_deltaCat_functor_inverse (n : ℕ) :
    ∃ (F : (Fin n → SimplexCategory) ⥤ DeltaCat.{u} n)
      (G : DeltaCat.{u} n ⥤ (Fin n → SimplexCategory)), F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ :=
  ⟨ULift.upFunctor, ULift.downFunctor, rfl, rfl⟩

end InfinityCat
