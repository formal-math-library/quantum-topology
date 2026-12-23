/-
The action on a module 2-category as a monoidal homomorphism over the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.JoinHTA1
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitPass

/-!
# The action over the endofunctors is monoidal

Let `M` be a linear module 2-category over `C`. It is a module 2-category over its endofunctors too,
and the action of `C` commutes with that of the endofunctors. So the action is a monoidal
homomorphism from `C` to the endofunctors of `M` over the endofunctors.

* `FurtherProofs.EmergentFermions.commHomomorphism`: this homomorphism.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory FarTopology.Fusion HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- **The action as a monoidal homomorphism to the endofunctors over the endofunctors.** -/
def commHomomorphism : MonoidalHomomorphism MC (OppEnd.monoidal k (evalModule k A)) :=
  have h := isEquivalence_unitPass k A
  homomorphismOfTensor (pairPassEquivalence k A)
    (Bicategory.Equivalence.mkOfAdjointifyCounit h.choose_spec.1.some h.choose_spec.2.some).symm
    (joinPass k A) (joinPass_natural k A) (joinPass_hta1 k A)

@[simp]
theorem commHomomorphism_toPseudofunctor : (commHomomorphism k A).toPseudofunctor = comm k A :=
  rfl

@[simp]
theorem commHomomorphism_χ_hom : (commHomomorphism k A).χ.hom = pairPassTrans k A :=
  rfl

end FurtherProofs.EmergentFermions

end
