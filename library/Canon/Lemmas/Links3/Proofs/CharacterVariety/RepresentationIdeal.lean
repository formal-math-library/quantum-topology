import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationAlgebra
import Canon.Published3.CharacterStack.RepresentationAlgebra

/-!
# The ideal of relations of the representations of a group

The homomorphisms of a group `Γ` into an affine group scheme with coordinate ring `O` have
coordinates, one for each element of `Γ` and each function in `O`.  The proofs have their own
version of the ideal of the relations between these coordinates. It is the official one.
-/

universe u

namespace Published3.Links.RepresentationIdeal

open CharacterStack

variable {k : Type u} [CommRing k] (O : Type u) [CommRing O] [HopfAlgebra k O]
  (Γ : Type u) [Group Γ]

/-- **Relations of representations.**  The relations between the coordinates of the homomorphisms of
`Γ` into the points are the same in both versions. -/
theorem homAlgebraIdeal_eq_repIdeal : Canon.homAlgebraIdeal (k := k) O Γ = repIdeal k O Γ :=
  le_antisymm
    (le_iInf fun R => le_iInf fun _ => le_iInf fun _ => le_iInf fun ρ =>
      iInf_le_of_le ⟨CommAlgCat.of k R, ρ⟩ le_rfl)
    (le_iInf fun p => iInf_le_of_le p.ring (iInf_le_of_le inferInstance
      (iInf_le_of_le inferInstance (iInf_le_of_le p.hom le_rfl))))

end Published3.Links.RepresentationIdeal
