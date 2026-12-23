/-
The unit cells of a monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.TriangleAxiom

/-!
# The unit of a monoidal homomorphism

A homomorphism between monoidal bicategories with a comparison of tensor products and natural
associativity cells that satisfy (HTA1) is monoidal as soon as it takes the unit to an object
equivalent to the unit.

* `FurtherProofs.EmergentFermions.exists_homomorphismUnit`: the unit cells exist.
* `FurtherProofs.EmergentFermions.homomorphismOfTensor`: the monoidal homomorphism.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'} {F : M ⥤ᵖ M'}
  (χ : Bicategory.Equivalence ((F.prod F).comp MB'.tensor) (MB.tensor.comp F))
  (e : Bicategory.Equivalence MB'.tensorUnit.unit (F.obj MB.tensorUnit.unit))
  (ω : ∀ x y z, AssocCell (S := MB.toTensorAssociator) (S' := MB'.toTensorAssociator) χ.hom x y z)
  (hω : AssocCellNatural χ.hom ω) (h : HTA1 χ.hom ω MB.pentagonator MB'.pentagonator)

include e hω h

/-- **The unit cells of a monoidal homomorphism follow from its associativity cells**, if the
image of the unit is equivalent to the unit. -/
theorem exists_homomorphismUnit :
    ∃ (ι : Bicategory.Equivalence MB'.tensorUnit.unit (F.obj MB.tensorUnit.unit))
      (γ : ∀ x, LeftUnitCell χ.hom ι.hom x) (δ : ∀ x, RightUnitCell χ.hom ι.hom x),
      LeftUnitCellNatural χ.hom ι.hom γ ∧ RightUnitCellNatural χ.hom ι.hom δ ∧
      HTA2 χ.hom ι.hom ω γ δ MB.twoUnitors MB'.twoUnitors := by
  have hχ : ∀ A B, Bicategory.IsEquivalence (χApp χ.hom A B) := fun A B =>
    (TensorComparison.isEquivalence_app χ (A, B)).1
  obtain ⟨ι, hι, ⟨δ₀⟩⟩ := exists_rightEdge_iso χ.hom (x := e.hom) ⟨_, ⟨e.unit⟩, ⟨e.counit⟩⟩
    (hχ _ _)
  obtain ⟨γ, hγ, tγ⟩ := exists_leftUnitCell hχ MB.twoUnitors MB'.twoUnitors hι hω δ₀
  obtain ⟨δ, hδ, tδ⟩ := exists_rightUnitCell hχ MB.twoUnitors MB'.twoUnitors hι hω
    (γ MB.tensorUnit.unit) (hγ (𝟙 _))
  obtain rfl : δ MB.tensorUnit.unit = δ₀ := MiddleTriangle.unique hχ _ _ hι (tδ _) (tγ _)
  obtain ⟨ι', ⟨η⟩, ⟨ε⟩⟩ := hι
  let H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit :=
    { toPseudofunctor := F
      χ := χ
      ι := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
      ω := ω
      ω_naturality := hω
      γ := γ
      γ_naturality := hγ
      δ := δ
      δ_naturality := hδ }
  exact ⟨H.ι, γ, δ, hγ, hδ, H.hta2_of_middleOver (MonoidalHomomorphismData.middleOver_id h
    (fun B => MonoidalHomomorphismData.middleOver_of_triangle (H := H) hχ (tγ B))
    fun A => MonoidalHomomorphismData.middleOver_of_triangle (H := H) hχ (tδ A))⟩

/-- A monoidal homomorphism from its comparison of tensor products. -/
def homomorphismOfTensor : MonoidalHomomorphism MB MB' where
  toPseudofunctor := F
  χ := χ
  ι := (exists_homomorphismUnit χ e ω hω h).choose
  ω := ω
  ω_naturality := hω
  γ := (exists_homomorphismUnit χ e ω hω h).choose_spec.choose
  γ_naturality := (exists_homomorphismUnit χ e ω hω h).choose_spec.choose_spec.choose_spec.1
  δ := (exists_homomorphismUnit χ e ω hω h).choose_spec.choose_spec.choose
  δ_naturality := (exists_homomorphismUnit χ e ω hω h).choose_spec.choose_spec.choose_spec.2.1
  hta1 := h
  hta2 := (exists_homomorphismUnit χ e ω hω h).choose_spec.choose_spec.choose_spec.2.2

end FurtherProofs.EmergentFermions

end
