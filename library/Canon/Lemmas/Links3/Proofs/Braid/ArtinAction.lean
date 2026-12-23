import Canon.Braid.ArtinRepresentation
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.Braid.Artin.Action

/-!
# Artin's action on a free group in the proofs

The proofs use an action `Canon.BraidGroup.artinAction` of their own presentation of the braid group
on the free group.  It is the official representation `Braid.artinRepresentation`.

## Main results

* `Published3.Links.ArtinAction.artinAction_comp_eq`: the two actions are the same.
* `Published3.Links.ArtinAction.artinRepresentation_σ_inv_of`: the words of the proofs for the
  inverse of a generator are the values of the official representation.
-/

namespace Published3.Links.ArtinAction

variable {n : ℕ}

/-- **Artin's representation.**  Under every homomorphism between the two braid groups that matches
the generators, the action of the proofs is the official representation.  There is exactly one such
homomorphism, and it is an isomorphism, by `Published3.Links.exists_braidGroup_equiv_σ`. -/
theorem artinAction_comp_eq (f : Braid.BraidGroup n →* Canon.BraidGroup n)
    (hf : ∀ i, f (Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i) :
    Canon.BraidGroup.artinAction.comp f = Braid.artinRepresentation n :=
  Braid.BraidGroup.hom_ext fun i => Canon.BraidGroup.mulAut_ext fun c => by
    rw [MonoidHom.comp_apply, hf, Canon.BraidGroup.artinAction_σ, Canon.BraidGroup.artinAut_of,
      Braid.artinRepresentation, Braid.BraidGroup.lift_σ, FreeGroup.artinEquiv_apply]
    exact FreeGroup.lift_apply_of.symm

/-- **The inverse of a generator.**  The official representation sends the inverse of the generator
`σ i` to an automorphism whose value at a free generator is the word of the proofs. -/
theorem artinRepresentation_σ_inv_of (i : Fin (n - 1)) (c : Fin n) :
    Braid.artinRepresentation n (Braid.BraidGroup.σ i)⁻¹ (FreeGroup.of c) =
      Canon.BraidGroup.artinImageInv i c := by
  rw [map_inv, Braid.artinRepresentation, Braid.BraidGroup.lift_σ, MulAut.inv_def]
  exact FreeGroup.lift_apply_of

end Published3.Links.ArtinAction
