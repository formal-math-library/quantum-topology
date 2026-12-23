/-
Equivalences of monoidal homomorphisms have inverses.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image

/-!
# Inverses of equivalences of monoidal homomorphisms

Two monoidal homomorphisms may be equivalent by a transformation that respects their tensor
products. This relation is symmetric.

## Main results

* `SymBicatGeneral.mbta1_of_comp`: (MBTA1) cancels equivalences.
* `FurtherProofs.EmergentFermions.AreTensorEquivalent.symm`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

namespace SymBicatGeneral

/-- (MBTA1) cancels transformations with equivalences as components. -/
theorem mbta1_of_comp (θ : MonoidalTransformationData H₁ H₂)
    (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a)) (ψ : MonoidalTransformationData H₂ H₃)
    (h : θ.MBTA1) (hc : (compMTD θ ψ).MBTA1) : ψ.MBTA1 := fun A B C => by
  have e₁ := tensorNat_vcomp S' (θ.tensorMod A B) (ψ.tensorMod A B) (idNat (θ.app C))
    (idNat (ψ.app C)) (tensorator S'.tensor _ _ _ _) (Iso.refl _) ((compMTD θ ψ).tensorMod A B)
    (idNat ((compMTD θ ψ).app C)) rfl (idNat_comp _ _)
  have e₂ := tensorNat_vcomp S' (idNat (θ.app A)) (idNat (ψ.app A)) (θ.tensorMod B C)
    (ψ.tensorMod B C) (Iso.refl _) (tensorator S'.tensor _ _ _ _) (idNat ((compMTD θ ψ).app A))
    ((compMTD θ ψ).tensorMod B C) (idNat_comp _ _) rfl
  have h' := AssocAxiomPrism.congr e₁
    (assocNat_comp S' (θ.app A) (ψ.app A) (θ.app B) (ψ.app B) (θ.app C) (ψ.app C)) e₂
    ((mbta1_iff_prism (compMTD θ ψ) A B C).1 (hc A B C))
  exact (mbta1_iff_prism ψ A B C).2 (AssocAxiomPrism.of_comp ((mbta1_iff_prism θ A B C).1 (h A B C))
    h' (whiskerLeft_injective_of_isEquivalence
        (isEquivalence_tensorHom S' (isEquivalence_tensorHom S' (hθ A) (hθ B)) (hθ C))))

end SymBicatGeneral

namespace FurtherProofs.EmergentFermions

/-- Equivalences of monoidal homomorphisms have inverses. -/
theorem AreTensorEquivalent.symm {H H' : MonoidalHomomorphismData U U'}
    (h : AreTensorEquivalent H H') : AreTensorEquivalent H' H := by
  obtain ⟨θ, hθ, h⟩ := h
  obtain ⟨ψ, e, he, -, hψ⟩ := SymBicatGeneral.exists_rightInverse θ hθ
  exact ⟨ψ, hψ, SymBicatGeneral.mbta1_of_comp θ hθ ψ h
    (e.mbta1 he (SymBicatGeneral.idMTD_mbta1 H))⟩

end FurtherProofs.EmergentFermions

