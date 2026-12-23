import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Subcategory

/-!
# Fully embedded monoidal categories

An idempotent complete monoidal category with direct sums that embeds fully into a fusion category
is a fusion category.

## Main results

* `FurtherProofs.EmergentFermions.isFusion_of_embedding`.
-/

universe w v v₁ u u₁

open CategoryTheory Limits MonoidalCategory TensorCat

namespace FurtherProofs.EmergentFermions

/-- An idempotent complete monoidal category with direct sums that embeds fully into a fusion
category over an algebraically closed field is a fusion category. -/
theorem isFusion_of_embedding (k : Type w) [Field k] [IsAlgClosed k] {A : Type u₁}
    [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [IsIdempotentComplete A]
    [HasBinaryBiproducts A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [IsFusion k B] (F : A ⥤ B) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] : IsFusion k A := by
  have : IsThickMonoidal F.essImage := isThickMonoidal_essImage F
  have : IsFusion k F.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k F.essImage
  let I : A ⥤ F.essImage.FullSubcategory := F.essImage.lift F F.obj_mem_essImage
  let _ : I.Monoidal := SubcategoryLift.monoidal F.essImage F _
  have : I.Additive := SubcategoryLift.additive F.essImage F _
  have : I.Linear k := SubcategoryLift.linear F.essImage F _
  have : I.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨F.essImage.isoMk W.property.getIso⟩⟩⟩
  have : I.IsEquivalence := { }
  have h : IsTensorEquivalent k A F.essImage.FullSubcategory :=
    ⟨I, inferInstance, IsTensorFunctor.of_isEquivalence I, inferInstance⟩
  exact h.symm.isFusion

end FurtherProofs.EmergentFermions
