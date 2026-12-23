import Canon.Lemmas.FurtherTheorems.RelativeProduct.Involution
import Canon.Lemmas.ModularExtension.Relative.Recognition
import Canon.ModularExtension.Product

/-!
# The relative product over super vector spaces

For extensions of a category whose Müger centre is the category `sVec` of super vector spaces, the
relative product over `sVec` is the condensation of the diagonal fermion
(`FurtherTheorems.isRelativeProduct_iff_isDiagonalCondensation`).  So the product of modular extensions
over `sVec` is their relative product (`TensorCat.isProductOverSVec_iff_isRelativeProduct`).
-/

open CategoryTheory MonoidalCategory TensorCat StandardForms.GaloisSignature

universe u u₁ u₂

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

namespace FurtherTheorems

open RelativeProduct

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type 1} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₂} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- **For `E = sVec` the relative product is the condensation of the diagonal fermion.** -/
theorem isRelativeProduct_iff_isDiagonalCondensation {η : SVec.1 ⥤ B} [η.Braided]
    (hη : IsBraidedFusionOver ℂ η) {ι : B ⥤ M} [ι.Braided] (hι : IsMinimalExtension ι)
    {κ : SVec.1 ⥤ N} [κ.Braided] (hκ : IsMinimalExtension κ) {j : B ⥤ Z} [j.Braided] :
    IsRelativeProduct η (𝟭 SVec.1) ι κ j (η ⋙ j) ↔
      IsDiagonalCondensation ι κ j (η.obj SVec.fermion) := by
  obtain ⟨_, _, _, _, _, _, -⟩ := id hη
  obtain ⟨_, -, _, _, _, _, -⟩ := id hι
  obtain ⟨_, -, _, _, _, _, -⟩ := id hκ
  obtain ⟨ε⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  constructor
  · rintro ⟨-, -, -, -, P, _, _, _, _, _, _, _, h1, h2, h3, T, _, hT, hb, A, _, _, hA, h, H, h4, h5,
      h6, h7, h8, -⟩
    exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, h1, h2, h3, T, inferInstance, hT, hb, A, inferInstance,
      inferInstance, hA, (isGluingAlgebra_iff_of_involution (η ⋙ ι) κ T
        ⟨fun i => SVec.not_nonempty_fermion_iso_unit ⟨i⟩⟩
        (fun X _ => SVec.nonempty_iso_unit_or_fermion_of_simple X) SVec.simple_fermion ε hT hb
        hA).1 ((Published3.IsGluingAlgebra.id_comp_iff (η ⋙ ι) κ T).1 h), H, h4, h5, h6, h7, h8⟩
  · rintro ⟨P, _, _, _, _, _, _, _, h1, h2, h3, T, _, hT, hb, A, _, _, hA, h, H, h4, h5, h6, h7, u,
      hu, hu'⟩
    let _ := Functor.constUnitMonoidalB B (D := N)
    obtain ⟨e, _⟩ := exists_prod'_const_iso ι T
    have h8 : IsCondensation (Functor.prod' ι ((Functor.const B).obj (𝟙_ N)) ⋙ T) A j :=
      ⟨H, h4, h5, h6, h7, u ≫ (Functor.associator j H (LocalMod.forget A)).inv, inferInstance,
        fun c => isIso_comp_id_act (hu' c)⟩
    exact isRelativeProduct_of_isCondensation hη hι hκ hT hb hA
      ((isGluingAlgebra_iff_of_involution (η ⋙ ι) κ T
        ⟨fun i => SVec.not_nonempty_fermion_iso_unit ⟨i⟩⟩
        (fun X _ => SVec.nonempty_iso_unit_or_fermion_of_simple X) SVec.simple_fermion ε hT hb
        hA).2 h) (h8.of_iso e)

end FurtherTheorems

namespace TensorCat

/-- **The product of modular extensions over `sVec`** is the relative product over the symmetric
category `sVec`, embedded onto the Müger centre of `B`. -/
theorem isProductOverSVec_iff_isRelativeProduct [IsFusion ℂ B] {E₁ : ModularExtension B}
    {E₂ : ModularExtension SVec.1} {E₃ : ModularExtension B} :
    IsProductOverSVec E₁ E₂ E₃ ↔ ∃ (η : SVec.1 ⥤ B) (_ : η.Braided),
      FurtherTheorems.IsRelativeProduct η (𝟭 SVec.1) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) := by
  constructor
  · rintro ⟨η, _, h1, h2, h3, h4, h5, h⟩
    have hη : IsBraidedFusionOver ℂ η :=
      ⟨inferInstance, inferInstance, h1, h2, h3, h4, h5.symm⟩
    exact ⟨η, ‹_›, (FurtherTheorems.isRelativeProduct_iff_isDiagonalCondensation hη
      E₁.isMinimalExtension E₂.isMinimalExtension).2 h⟩
  · rintro ⟨η, _, h⟩
    have hη := h.1
    exact ⟨η, ‹_›, hη.additive, hη.linear, hη.full, hη.faithful, hη.essImage_eq.symm,
      (FurtherTheorems.isRelativeProduct_iff_isDiagonalCondensation hη E₁.isMinimalExtension
        E₂.isMinimalExtension).1 h⟩

end TensorCat
