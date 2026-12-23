import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SmallBraided
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.Lemmas.TensorCat.WittGroup.Superization
import Canon.Lemmas.TensorCat.WittRelation.ProductExists

/-!
# Products of braided fusion categories with a nondegenerate factor

## Main results

* `FurtherProofs.EmergentFermions.exists_isDeligneProduct`: two braided fusion categories have a
  product with objects in any universe.
* `FurtherProofs.EmergentFermions.centralizer_essImage_fstFunctor`: in a product the centralizer
  of a nondegenerate factor is the other factor.
* `FurtherProofs.EmergentFermions.exists_isFusion_centralizer_essImage`: a nondegenerate braided
  fusion category splits off from every nondegenerate one to which it has a braided functor.
-/

universe w v u₁ u₂ u

open CategoryTheory Functor.LaxMonoidal Limits MonoidalCategory TensorCat

namespace FurtherProofs.EmergentFermions

variable (k : Type w) [Field k] [IsAlgClosed k]

section Product

attribute [local instance] matCompletionLinear

/-- **Two braided fusion categories have a braided Deligne product** with objects in any
universe. -/
theorem exists_isDeligneProduct
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C]
    (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [IsFusion k D] :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion k P) (T : C × D ⥤ P)
      (_ : T.Monoidal), IsDeligneProduct k T ∧ IsProdBraided T := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have hT := DeligneProduct.isDeligneProduct_box k C D
  have hF : IsFusion k (DeligneProduct k C D) := hT.isFusion
  obtain ⟨P, iP, iPP, iPL, iPM, hP, G, hGm, hGt, hGe⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, u} k (DeligneProduct k C D)
  let _ : BraidedCategory P := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  have hG : IsBraidedEquivalent k P (DeligneProduct k C D) := ⟨G, inferInstance, hGt, hGe⟩
  obtain ⟨T, hTm, hT', hb⟩ := exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k hT
    (DeligneProduct.isProdBraided_box k C D) (.refl k C) (.refl k D) hG.symm
  exact ⟨P, iP, iPP, iPL, iPM, inferInstance, hP, T, hTm, hT', hb⟩

end Product

variable {k} {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]

section Centralizer

variable {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P] {T : C × D ⥤ P} [T.Monoidal]

/-- **The centralizer of a nondegenerate factor** of a braided Deligne product is the other
factor. -/
theorem centralizer_essImage_fstFunctor (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hC : HasTrivialMugerCenter C) :
    centralizer (fstFunctor T).essImage = (sndFunctor T).essImage := by
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := hT.additive_sndFunctor
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  rw [hasTrivialMugerCenter_iff_forall_simple k] at hC
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  refine le_antisymm (fun Z hZ => ?_) ?_
  · obtain ⟨n, S, b, hS, ⟨hb'⟩, ⟨i⟩⟩ := exists_bicone_simple k Z
    suffices h : (sndFunctor T).essImage b.pt from
      (sndFunctor T).essImage.prop_of_iso i.symm h
    refine essImage_of_isBilimit (sndFunctor T) hb' fun j => ?_
    have hSj : centralizer (fstFunctor T).essImage (S j) :=
      centralizer_of_retract ⟨b.ι j ≫ i.inv, i.hom ≫ b.π j, by simp⟩ hZ
    obtain ⟨X, Y, hX, hY, ⟨l⟩⟩ := (hT.simple_iff_exists_iso_obj (S j)).1 (hS j)
    obtain ⟨eX⟩ := hC X hX ((mugerCenter_iff C).2 fun X' => by
      have h1 := hb.doubleBraiding X X' Y (𝟙_ D)
      have h2 : (β_ (T.obj (X, Y)) (T.obj (X', 𝟙_ D))).hom ≫
          (β_ (T.obj (X', 𝟙_ D)) (T.obj (X, Y))).hom = 𝟙 _ :=
        (hSj _ ((fstFunctor T).obj_mem_essImage X')).of_iso_left l
      have h3 : (β_ Y (𝟙_ D)).hom ≫ (β_ (𝟙_ D) Y).hom = 𝟙 (Y ⊗ 𝟙_ D) := centralize_unit_right Y
      rw [h2, Category.id_comp, h3] at h1
      have hne : 𝟙 (Y ⊗ 𝟙_ D) ≠ 0 := fun h0 => id_nonzero Y (by
        rw [← (ρ_ Y).inv_hom_id, ← Category.id_comp (ρ_ Y).hom, h0, zero_comp, comp_zero])
      refine hT.eq_of_map_eq hne ?_
      rw [← cancel_epi (μ T (X, Y) (X', 𝟙_ D)), ← h1]
      exact ((congrArg (μ T (X, Y) (X', 𝟙_ D) ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm)
    exact ⟨Y, ⟨(l ≪≫ T.mapIso (eX.prod (Iso.refl Y))).symm⟩⟩
  · rintro Z ⟨V, ⟨i⟩⟩
    refine centralizer_of_iso i ?_
    rintro S ⟨X, ⟨j⟩⟩
    exact (hb.centralize_map_prod (centralize_unit_left X)
      (centralize_unit_right V)).of_iso_right j

end Centralizer

section Factorization

variable [CharZero k] {Z : Type u₂} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  [MonoidalCategory Z] [BraidedCategory Z] [IsFusion k Z]

/-- A braided functor out of a nondegenerate braided fusion category is fully faithful, and its
image is nondegenerate. -/
theorem hasTrivialMugerCenter_essImage (α : C ⥤ Z) [α.Braided] [α.Additive] [α.Linear k]
    (hC : HasTrivialMugerCenter C) :
    ∃ _ : IsThickMonoidal α.essImage, ∃ _ : IsFusion k α.essImage.FullSubcategory,
      HasTrivialMugerCenter α.essImage.FullSubcategory ∧
      FPdimCat k α.essImage.FullSubcategory = FPdimCat k C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Z)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hZ1 : Simple (𝟙_ Z) := IsFusion.simple_unit k Z
  have : α.Full := full_of_hasTrivialMugerCenter k α hC (IsTensor.unit_end (k := k)).2
  have : α.Faithful := faithful_of_monoidal k α (id_nonzero (𝟙_ Z))
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, -⟩ := exists_isBraidedEquivalent_essImage k α
  have hKF : IsFusion k α.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k α.essImage
  have hI : IsBraidedEquivalent k C α.essImage.FullSubcategory :=
    ⟨I, hIb, IsTensorFunctor.of_isEquivalence I, hIe⟩
  exact ⟨hK, hKF, hI.hasTrivialMugerCenter_iff.mp hC,
    (FPdimCat_eq_of_isTensorEquivalent k hI.isTensorEquivalent).symm⟩

/-- **A nondegenerate braided fusion category splits off** from every nondegenerate one to which it
has a braided functor: the centralizer of the image is nondegenerate, and the dimensions
multiply. -/
theorem exists_isFusion_centralizer_essImage (α : C ⥤ Z) [α.Braided] [α.Additive] [α.Linear k]
    (hC : HasTrivialMugerCenter C) (hZ : HasTrivialMugerCenter Z) :
    ∃ _ : IsFusion k (centralizer α.essImage).FullSubcategory,
      HasTrivialMugerCenter (centralizer α.essImage).FullSubcategory ∧
      FPdimCat k Z = FPdimCat k C * FPdimCat k (centralizer α.essImage).FullSubcategory := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Z)
  obtain ⟨hK, hKF, hKM, hdim⟩ := hasTrivialMugerCenter_essImage (k := k) α hC
  obtain ⟨hT, hiff⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    α.essImage ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hKM)
  have hK'F : IsFusion k (centralizer α.essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  refine ⟨hK'F, (isNondegenerate_iff_hasTrivialMugerCenter k).mp
    (hiff.mp ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hZ)), ?_⟩
  rw [hT.FPdimCat_eq_mul, hdim]

end Factorization

end FurtherProofs.EmergentFermions
