/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SuperClassOf
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.TransparentUnit
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# Two categories over super vector spaces that act centrally on a fusion category

Let `A` and `B` be braided fusion categories with `sVec` as Müger centre, and let `L : A ⥤ Z(D)`
and `R : B ⥤ Z(D)` be braided functors to the Drinfeld centre of a fusion category `D` whose images
centralize each other, that agree on `sVec`, and such that everything that centralizes both images
comes from `sVec`.

* `TensorCat.exists_fullyFaithful_of_centralPair`: then `A ⊠_sVec B` embeds in the Drinfeld centre
  of `D`, and its dimension is half of that of the centre, so it is the relative centre of `D`.

If `R` is braided for the reversed braiding instead, then

* `TensorCat.FPdimCat_mul_FPdimCat_of_centralPair`: `FPdim A * FPdim B = (FPdim D) ^ 2`.
* `TensorCat.isSuperWittEquivalent_of_centralPair`: `A` and `B` are Witt equivalent over `sVec`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u u₁ u₂ u₃

namespace TensorCat

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type u₃} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion k A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {e : (SuperVec k).1 ⥤ A} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  {e' : (SuperVec k).1 ⥤ B} [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

/-- **The tensor product over super vector spaces of two categories that generate a relative
centre.**  Let `L` and `R` be fully faithful braided functors to the Drinfeld centre of a fusion
category `D` whose images centralize each other and that agree on the odd lines.  If everything that
centralizes both images comes from super vector spaces, then the tensor product over super vector
spaces of the two categories embeds in the Drinfeld centre, and it has half the dimension. -/
theorem exists_fullyFaithful_of_centralPair (he : e.essImage = mugerCenter A)
    (L : A ⥤ DrinfeldCenter D) [L.Braided] [L.Additive] [L.Linear k] [L.Full] [L.Faithful]
    (R : B ⥤ DrinfeldCenter D) [R.Braided] [R.Additive] [R.Linear k] [R.Full] [R.Faithful]
    (hc : ∀ a b, Centralize (L.obj a) (R.obj b))
    (hi : L.obj (e.obj (SuperVec.fermionLine k)) ≅ R.obj (e'.obj (SuperVec.fermionLine k)))
    (hcen : centralizer (L.essImage ⊔ R.essImage) ≤ (mugerCenter A).map L)
    {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
    [BraidedCategory Q] [IsFusion k Q] (hQ : IsSuperTensorProduct k e e' Q) :
    ∃ (Ψ : Q ⥤ DrinfeldCenter D) (_ : Ψ.Braided), Ψ.Additive ∧ Ψ.Linear k ∧ Ψ.Full ∧ Ψ.Faithful ∧
      2 * FPdimCat k Q = FPdimCat k D ^ 2 := by
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have hZ : IsFusion k (DrinfeldCenter D) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : Simple (𝟙_ (DrinfeldCenter D)) := IsFusion.simple_unit k _
  have hZM : HasTrivialMugerCenter (DrinfeldCenter D) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter D)
  obtain ⟨F, _, _, _, _, _, F', _, _, _, _, _, Ψ, _, _, _, _, _, hF₁, -, hF₂, hF, hF'⟩ :=
    hQ.exists_lift_of_pair k L R he hc hi
  refine ⟨Ψ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  -- the image of the tensor product is a fusion subcategory
  have := IsLocallyFinite.hasFiniteBiproducts k Q
  have : IsIdempotentComplete Q := by
    obtain ⟨_, -⟩ := IsLocallyFinite.abelian (k := k) (C := Q)
    infer_instance
  have := hasBinaryBiproducts_of_finite_biproducts Q
  have hT : IsThickMonoidal Ψ.essImage := isThickMonoidal_essImage Ψ
  have hT' : IsFusion k Ψ.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k Ψ.essImage
  have hd : FPdimCat k Q = FPdimCat k Ψ.essImage.FullSubcategory :=
    FPdimCat_eq_of_isTensorEquivalent k
      (SubcategoryLift.isTensorEquivalent Ψ.essImage Ψ (Ψ.obj_mem_essImage ·) fun _ h => h)
  let s : (SuperVec k).1 ⥤ DrinfeldCenter D := e ⋙ L
  let ψ := SuperVec.fermionLine k
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k s
  have hinv : IsInvertible (s.obj ψ) :=
    (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).2
      (GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k t)
  have hψ : s.obj ψ ≅ Ψ.obj (F.obj (e.obj ψ)) := (hF _).some.symm
  -- it consists of the objects that centralize the odd line
  have hP : ∀ X, Ψ.essImage X ↔ Centralize X (s.obj ψ) := fun X => by
    constructor
    · rintro ⟨Y, ⟨i⟩⟩
      have h := mugerCenter_map_of_generation k F F' hF₁ hF₂ (he ▸ e.obj_mem_essImage ψ)
      exact (((mugerCenter_iff Q).1 h Y).symm.map Ψ).of_iso_left i |>.of_iso_right hψ.symm
    · intro hX
      rw [← centralizer_centralizer_eq_of_mugerCenter_simple_iso_unit k
        ((hasTrivialMugerCenter_iff_forall_simple k).1 hZM) Ψ.essImage]
      intro W hW
      obtain ⟨a, ha, ⟨i⟩⟩ := hcen W (by
        rintro Z (⟨a, ⟨i⟩⟩ | ⟨b, ⟨i⟩⟩)
        · exact hW Z ⟨F.obj a, ⟨(hF a).some ≪≫ i⟩⟩
        · exact hW Z ⟨F'.obj b, ⟨(hF' b).some ≪≫ i⟩⟩)
      obtain ⟨V, ⟨j⟩⟩ : e.essImage a := he ▸ ha
      exact (centralizer_essImage_iff_centralize_fermionLine s X).2 hX W ⟨V, ⟨L.mapIso j ≪≫ i⟩⟩
  rw [hd, ← DrinfeldCenter.FPdimCat_eq_sq k, FPdimCat_eq_two_mul_of_centralizes k hZM t
    (isEmpty_fermion_iso_unit k hinv (SuperVec.braiding_map_fermionLine k s) two_ne_zero)
    Ψ.essImage fun X _ => hP X]

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

open SuperBraidedFusionCat in
/-- Let `A` and the reverse of `B` act centrally on a fusion category `D`, so that the actions
centralize each other and agree on `sVec`, the action of `sVec` is full, and everything that
centralizes both actions comes from `sVec`.  For models of `A` and `B` the tensor product over
`sVec` of the first and the reverse of the second embeds in the Drinfeld centre of `D`, and it has
half the dimension. -/
theorem exists_isSuperTensorProduct_of_centralPair (he : e.essImage = mugerCenter A)
    (he' : e'.essImage = mugerCenter B) (L : A ⥤ DrinfeldCenter D) [L.Braided] [L.Additive]
    [L.Linear k] (R : RevBraided B ⥤ DrinfeldCenter D) [R.Braided] [R.Additive] [R.Linear k]
    (hc : ∀ a b, Centralize (L.obj a) (R.obj b)) (α : RevBraided.superEmb e' ⋙ R ≅ e ⋙ L)
    [(e ⋙ L).Full] (hcen : centralizer (L.essImage ⊔ R.essImage) ≤ (mugerCenter A).map L) :
    ∃ A₀ B₀ P : SuperBraidedFusionCat.{v, v} k, IsBraidedEquivalent k A₀.Obj A ∧
      IsBraidedEquivalent k B₀.Obj B ∧ IsSuperTensorProduct k A₀.emb B₀.reverse.emb P.Obj ∧
      ∃ (Ψ : P.Obj ⥤ DrinfeldCenter D) (_ : Ψ.Braided), Ψ.Additive ∧ Ψ.Linear k ∧ Ψ.Full ∧
        Ψ.Faithful ∧ 2 * FPdimCat k P.Obj = FPdimCat k D ^ 2 := by
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have hZ : IsFusion k (DrinfeldCenter D) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : Simple (𝟙_ (DrinfeldCenter D)) := IsFusion.simple_unit k _
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter D)
  have : L.Full := full_of_essImage_eq_mugerCenter k L e he
  have : L.Faithful := faithful_of_monoidal k L (id_nonzero _)
  have : (RevBraided.superEmb e' ⋙ R).Full := Functor.Full.of_iso α.symm
  have : R.Full := full_of_essImage_eq_mugerCenter k R (RevBraided.superEmb e')
    (RevBraided.essImage_superEmb_eq_mugerCenter he')
  have : R.Faithful := faithful_of_monoidal k R (id_nonzero _)
  obtain ⟨A₀, H, _, hH, _⟩ := exists_isBraidedEquivalent_superBraidedFusionCat he
  obtain ⟨B₀, H', _, hH', _⟩ := exists_isBraidedEquivalent_superBraidedFusionCat he'
  have := hH.additive
  have := hH.linear
  have := hH'.additive
  have := hH'.linear
  obtain ⟨P, hP⟩ := exists_isSuperTensorProduct A₀ B₀.reverse
  let ψ := SuperVec.fermionLine k
  let i := nonempty_map_fermionLine_iso_of_isEquivalence (essImage_emb_eq_mugerCenter A₀) he H
  let i' := nonempty_map_fermionLine_iso_of_isEquivalence (essImage_emb_eq_mugerCenter B₀) he' H'
  let R₀ : B₀.reverse.Obj ⥤ DrinfeldCenter D := RevBraided.map H' ⋙ R
  let _ : R₀.Braided := (inferInstance : (RevBraided.map H' ⋙ R).Braided)
  have : R₀.Additive := (inferInstance : (RevBraided.map H' ⋙ R).Additive)
  have : R₀.Linear k := (inferInstance : (RevBraided.map H' ⋙ R).Linear k)
  have : R₀.Full := (inferInstance : (RevBraided.map H' ⋙ R).Full)
  have : R₀.Faithful := (inferInstance : (RevBraided.map H' ⋙ R).Faithful)
  refine ⟨A₀, B₀, P, ⟨H, inferInstance, hH, inferInstance⟩, ⟨H', inferInstance, hH', inferInstance⟩,
    hP, exists_fullyFaithful_of_centralPair k (e' := B₀.reverse.emb)
      (essImage_emb_eq_mugerCenter A₀) (H ⋙ L) R₀ (fun a b => hc _ _)
      (L.mapIso i.some ≪≫ (α.app ψ).symm ≪≫ (R.mapIso i'.some).symm) (fun W hW => ?_) hP⟩
  obtain ⟨a, ha, ⟨j⟩⟩ := hcen W (by
    rintro Z (⟨a, ⟨i⟩⟩ | ⟨b, ⟨i⟩⟩)
    · exact hW Z (Or.inl ⟨H.objPreimage a, ⟨L.mapIso (H.objObjPreimageIso a) ≪≫ i⟩⟩)
    · exact hW Z (Or.inr ⟨H'.objPreimage b, ⟨R.mapIso (H'.objObjPreimageIso b) ≪≫ i⟩⟩))
  exact ⟨H.objPreimage a, mugerCenter_of_map H ((mugerCenter A).prop_of_iso
    (H.objObjPreimageIso a).symm ha), ⟨L.mapIso (H.objObjPreimageIso a) ≪≫ j⟩⟩

/-- **The dimensions of two categories that act centrally on a fusion category** so that they
centralize each other, agree on `sVec`, and have `sVec` as common centralizer: their product is the
square of the dimension of the fusion category. -/
theorem FPdimCat_mul_FPdimCat_of_centralPair (he : e.essImage = mugerCenter A)
    (he' : e'.essImage = mugerCenter B) (L : A ⥤ DrinfeldCenter D) [L.Braided] [L.Additive]
    [L.Linear k] (R : RevBraided B ⥤ DrinfeldCenter D) [R.Braided] [R.Additive] [R.Linear k]
    (hc : ∀ a b, Centralize (L.obj a) (R.obj b)) (α : RevBraided.superEmb e' ⋙ R ≅ e ⋙ L)
    [(e ⋙ L).Full] (hcen : centralizer (L.essImage ⊔ R.essImage) ≤ (mugerCenter A).map L) :
    FPdimCat k A * FPdimCat k B = FPdimCat k D ^ 2 := by
  obtain ⟨A₀, B₀, P, hA, hB, hP, -, -, -, -, -, -, hd⟩ :=
    exists_isSuperTensorProduct_of_centralPair k he he' L R hc α hcen
  rw [← hd, hP.two_mul_FPdimCat k, ← FPdimCat_eq_of_isTensorEquivalent k hA.isTensorEquivalent,
    ← FPdimCat_eq_of_isTensorEquivalent k hB.isTensorEquivalent]
  rfl

open SuperBraidedFusionCat in
/-- **A fusion category with two commuting central actions is a Witt equivalence.**  Let `A` and
`B` be braided fusion categories with `sVec` as Müger centre, and let `A` and the reverse of `B` act
centrally on a fusion category `D` so that the actions centralize each other and agree on `sVec`.
If the action of `sVec` is full and everything that centralizes both actions comes from `sVec`, then
`A` and `B` are Witt equivalent over `sVec`. -/
theorem isSuperWittEquivalent_of_centralPair {D : Type (v + 1)} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
    (he : e.essImage = mugerCenter A) (he' : e'.essImage = mugerCenter B)
    (L : A ⥤ DrinfeldCenter D) [L.Braided] [L.Additive] [L.Linear k]
    (R : RevBraided B ⥤ DrinfeldCenter D) [R.Braided] [R.Additive] [R.Linear k]
    (hc : ∀ a b, Centralize (L.obj a) (R.obj b)) (α : RevBraided.superEmb e' ⋙ R ≅ e ⋙ L)
    [(e ⋙ L).Full] (hcen : centralizer (L.essImage ⊔ R.essImage) ≤ (mugerCenter A).map L) :
    IsSuperWittEquivalent k e e' := by
  obtain ⟨A₀, B₀, P, hA, hB, hP, Ψ, _, _, _, _, _, hd⟩ :=
    exists_isSuperTensorProduct_of_centralPair k he he' L R hc α hcen
  obtain ⟨P', hP'⟩ := exists_isSuperTensorProduct B₀ B₀.reverse
  rw [isSuperWittEquivalent_iff_superClass_eq he he' hA hB]
  refine mul_right_cancel (b := superClass B₀.reverse) ?_
  rw [← superClass_eq_mul hP, ← superClass_eq_mul hP',
    superClass_eq_one (isRelativeCenter_of_fullyFaithful k P.emb (essImage_emb_eq_mugerCenter P).le
      Ψ hd),
    superClass_eq_one (SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse hP')]

end TensorCat
