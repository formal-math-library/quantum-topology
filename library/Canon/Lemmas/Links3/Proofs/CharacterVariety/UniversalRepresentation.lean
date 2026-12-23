import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationAlgebra
import Canon.Published3.CharacterStack.UniversalRepresentation

/-!
# The universal representation of a group

The proofs have their own algebra of functions on the homomorphisms of a group into an affine group,
with a universal homomorphism. An isomorphism with the official algebra carries this homomorphism to
the official universal representation.
-/

open AffineGroup

universe u

namespace Published3.Links.UniversalRepresentation

variable {k H Γ : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [Group Γ]

/-- **The universal representations agree**, by an isomorphism of the two algebras. -/
theorem exists_algEquiv : ∃ e : Canon.HomAlgebra k H Γ ≃ₐ[k] CharacterStack.RepAlgebra k H Γ,
    ∀ γ : Γ, Points.map e.toAlgHom (Canon.HomAlgebra.universal γ) =
      CharacterStack.universalRep γ := by
  let p (R : CommAlgCat.{u} k) : Points k H R ≃* (Canon.affineGroupPoints k H).obj R :=
    { Equiv.refl _ with map_mul' := fun _ _ => rfl }
  let f : Canon.HomAlgebra k H Γ →ₐ[k] CharacterStack.RepAlgebra k H Γ :=
    Canon.HomAlgebra.lift (R := .of k (CharacterStack.RepAlgebra k H Γ))
      ((p _).toMonoidHom.comp CharacterStack.universalRep)
  let f' : CharacterStack.RepAlgebra k H Γ →ₐ[k] Canon.HomAlgebra k H Γ :=
    CharacterStack.RepAlgebra.eval ((p (Canon.HomAlgebra.alg k H Γ)).symm.toMonoidHom.comp
      Canon.HomAlgebra.universal)
  have hf (γ : Γ) (x : H) : f (Canon.HomAlgebra.coord γ x) = CharacterStack.RepAlgebra.coord γ x :=
    Canon.HomAlgebra.lift_coord _ γ x
  have hf' (γ : Γ) (x : H) :
      f' (CharacterStack.RepAlgebra.coord γ x) = Canon.HomAlgebra.coord γ x :=
    CharacterStack.RepAlgebra.eval_coord _ γ x
  refine ⟨AlgEquiv.ofAlgHom f f' (CharacterStack.RepAlgebra.algHom_ext fun γ x => ?_)
    (Canon.HomAlgebra.algHom_ext fun γ x => ?_), fun γ => Points.ext (hf γ)⟩
  · exact (congrArg f (hf' γ x)).trans (hf γ x)
  · exact (congrArg f' (hf γ x)).trans (hf' γ x)

end Published3.Links.UniversalRepresentation
