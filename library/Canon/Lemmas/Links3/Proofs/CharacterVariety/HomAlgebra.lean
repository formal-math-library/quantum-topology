/-
The algebra of functions on the homomorphisms of a group into an affine group.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.RepresentationIdeal

/-!
# The representation algebra

The functions on the homomorphisms of a group `Γ` into an affine group with the Hopf algebra `O` are
the polynomials in the coordinates of the values, modulo those that vanish at all homomorphisms.
The algebra of the proofs is the official one, with the same coordinates.
-/

universe u

namespace Published3.Links.HomAlgebra

open CharacterStack

/-- **The representation algebra.**  The isomorphism preserves the coordinates. -/
theorem exists_algEquiv (k : Type u) [CommRing k] (O : Type u) [CommRing O] [HopfAlgebra k O]
    (Γ : Type u) [Group Γ] : ∃ e : Canon.HomAlgebra k O Γ ≃ₐ[k] RepAlgebra k O Γ,
      ∀ γ x, e (Canon.HomAlgebra.coord γ x) = RepAlgebra.coord γ x :=
  ⟨Ideal.quotientEquivAlgOfEq k (RepresentationIdeal.homAlgebraIdeal_eq_repIdeal O Γ),
    fun _ _ => rfl⟩

end Published3.Links.HomAlgebra
