/-
A nondegenerate target for a braided fusion category.
-/
import Canon.Lemmas.ModularExtension.ChargedTruncation.CentreTruncation
import Canon.Lemmas.ModularExtension.ChargedTruncation.Coherence
import Canon.Lemmas.ModularExtension.ChargedTruncation.Extension
import Canon.Lemmas.ModularExtension.ChargedTruncation.Nonvanishing
import Canon.Lemmas.ModularExtension.ChargedTruncation.SelfDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.TannakianTarget
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.Anisotropic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.FreeModules
import Canon.Lemmas.TensorCat.GroupTheoretical.SuperTannakian
import Canon.Lemmas.TensorCat.WittGroup.FermionHalf

/-!
# A nondegenerate target for a braided fusion category

A largest transparent connected étale algebra of a braided fusion category `B` over `ℂ` gives a
braided functor to a braided fusion category whose Müger centre is that of vector spaces or of super
vector spaces. In the second case its minimal nondegenerate extension has twice the dimension.

* `FurtherProofs.EmergentFermions.exists_nondegenerate_of_isSlightlyDegenerate`: the extension of
  a slightly degenerate category.
* `FurtherProofs.EmergentFermions.exists_nondegenerate_of_anisotropic`: the two cases.
* `FurtherProofs.EmergentFermions.exists_braided_nondegenerate`: `B` has a braided functor to a
  nondegenerate category of at most twice the dimension of the image of any braided functor on `B`.
-/

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped CategoryTheory.Obj

universe u₁ v u

namespace FurtherProofs.EmergentFermions

/-- **A slightly degenerate braided fusion category sits in a nondegenerate one of twice the
dimension**, its minimal nondegenerate extension. -/
theorem exists_nondegenerate_of_isSlightlyDegenerate {B : Type u} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B]
    (hB : IsSlightlyDegenerate ℂ B) :
    ∃ (M : Type u) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (_ : IsFusion ℂ M) (ι : B ⥤ M)
      (_ : ι.Braided), ι.Additive ∧ ι.Linear ℂ ∧ HasTrivialMugerCenter M ∧
      FPdimCat ℂ M = 2 * FPdimCat ℂ B := by
  let _ := IsMultitensor.rigidCategory ℂ B
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have : IsFusion ℂ (DrinfeldCenter B) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  let _ := IsMultitensor.rigidCategory ℂ (DrinfeldCenter B)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DrinfeldCenter B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DrinfeldCenter B)
  let F := DrinfeldCenter.ofBraided B
  have : F.Full := DrinfeldCenter.full_ofBraided
  have : F.Faithful := DrinfeldCenter.faithful_ofBraided
  have : F.Additive := DrinfeldCenter.additive_ofBraided
  have : F.Linear ℂ := DrinfeldCenter.linear_ofBraided ℂ
  obtain ⟨f, w, hf, hfs, hβ, hff, hcl, hws, hm, hd⟩ := HigherFusion.exists_selfDual_charged hB
  obtain ⟨T, hT, hD⟩ := HigherFusion.exists_isCharged_drinfeldCenter hf hβ hff hcl hm hd
  obtain ⟨τ, k, hτ, hk, hcoh⟩ := hT.exists_isCoherent hT.exists_p₁₂_p₂₃_p₁₂_ne_zero
  obtain ⟨M, _, _, _, _, _, _, _, ι, _, hM, _, _, hmin, -⟩ :=
    HigherFusion.exists_extension_of_isCharged F hB hff hcl hT hD hcoh hτ hk
  have := hmin.additive
  have := hmin.linear
  have := hmin.full
  have := hmin.faithful
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, inferInstance, inferInstance, inferInstance, hM, ?_⟩
  -- the objects of the image of `B` are those that centralize the fermion
  obtain ⟨s, _, hs, _⟩ := hB.symm
  have := hs.additive
  have : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  obtain ⟨⟨e⟩, -, hne⟩ := exists_fermion_of_braided (s ⋙ (mugerCenter B).ι ⋙ ι)
    (id_nonzero (𝟙_ M))
  obtain ⟨_, I, _, _, _, _, -⟩ := exists_isBraidedEquivalent_essImage ℂ ι
  have : IsFusion ℂ ι.essImage.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory ℂ _
  rw [FPdimCat_eq_two_mul_of_centralizes ℂ hM e hne ι.essImage fun X _ => ?_,
    FPdimCat_eq_of_isTensorEquivalent ℂ (C := B)
      ⟨I, inferInstance, IsTensorFunctor.of_isEquivalence I, inferInstance⟩]
  rw [← centralizer_essImage_iff_centralize_fermionLine, ← hmin.centralizer_map_mugerCenter]
  refine ⟨fun h Y ⟨V, ⟨i⟩⟩ => h Y ⟨_, (s.obj V).property, ⟨i⟩⟩, fun h Y ⟨Z, hZ, ⟨i⟩⟩ => h Y ?_⟩
  exact ⟨s.objPreimage ⟨Z, hZ⟩,
    ⟨((mugerCenter B).ι ⋙ ι).mapIso (s.objObjPreimageIso ⟨Z, hZ⟩) ≪≫ i⟩⟩

/-- A braided fusion category whose only transparent connected étale algebra is the unit object sits
in a nondegenerate one of at most twice the dimension, and of the same dimension if its Müger centre
is Tannakian. -/
theorem exists_nondegenerate_of_anisotropic {B : Type u} [Category.{0} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B]
    (hB : ∀ (A : B) [MonObj A], IsCondensable ℂ A → (∀ Y, Centralize Y A) →
      Nonempty (A ≅ 𝟙_ B)) :
    ∃ (M : Type u) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (_ : IsFusion ℂ M) (ι : B ⥤ M)
      (_ : ι.Braided), ι.Additive ∧ ι.Linear ℂ ∧ HasTrivialMugerCenter M ∧
      FPdimCat ℂ M ≤ 2 * FPdimCat ℂ B ∧
      (IsTannakian ℂ (mugerCenter B).FullSubcategory → FPdimCat ℂ M ≤ FPdimCat ℂ B) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have : IsFusion ℂ (mugerCenter B).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory ℂ (mugerCenter B)
  have hpos := one_le_FPdimCat_of_isFusion ℂ B
  obtain h | h := forall_iso_unit_or_isBraidedEquivalent ℂ (S := (mugerCenter B).FullSubcategory)
    (fun X Y => ObjectProperty.hom_ext _ (X.property Y.obj (by trivial)))
    fun A _ hA => (hB ((mugerCenter B).ι.obj A) (isCondensable_map A ℂ (mugerCenter B).ι hA)
      fun Y => ((mugerCenter_iff B).1 A.property Y).symm).map fun e =>
        (mugerCenter B).isoMk e
  · have := IsFusion.simple_unit ℂ B
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 𝟭 B, inferInstance, inferInstance, inferInstance,
      (hasTrivialMugerCenter_iff_forall_simple ℂ).2 fun X hX hXB => ?_, by linarith,
      fun _ => le_rfl⟩
    exact (h ⟨X, hXB⟩ ((SemisimpleAbelian.simple_fullSubcategory_iff ℂ _ _).2 hX)).map
      (mugerCenter B).ι.mapIso
  · obtain ⟨M, _, _, _, _, _, _, ι, _, h1, h2, h3, h4⟩ :=
      exists_nondegenerate_of_isSlightlyDegenerate (B := B) h.symm
    have : Simple (SuperVec.fermionLine ℂ) := VecG.single_simple _
    exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ι, inferInstance, h1, h2, h3, h4.le, fun h5 => absurd
        ((FurtherTheory.isTannakian_congr ℂ h).2 h5) (not_isTannakian_of_braiding_eq_neg two_ne_zero
          (SuperVec.fermionLine ℂ) (id_nonzero _) (VecG.braiding_single_sVec ℂ))⟩

/-- **A braided fusion category has a braided functor to a nondegenerate one** of at most twice the
dimension of its image under any braided functor, and of at most the dimension of this image if its
Müger centre is Tannakian. -/
theorem exists_braided_nondegenerate {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] :
    ∃ (M : Type u) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (_ : IsFusion ℂ M) (F : B ⥤ M)
      (_ : F.Braided), F.Additive ∧ F.Linear ℂ ∧ HasTrivialMugerCenter M ∧
      ∀ (Q : Type u₁) [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
        [BraidedCategory Q] [IsFusion ℂ Q] (Φ : B ⥤ Q) [Φ.Braided] [Φ.Additive] [Φ.Linear ℂ]
        (S : ObjectProperty Q) [IsFusionSubcategory ℂ S] [IsFusion ℂ S.FullSubcategory],
        (∀ X, S (Φ.obj X)) → FPdimCat ℂ M ≤ 2 * FPdimCat ℂ S.FullSubcategory ∧
          (IsTannakian ℂ (mugerCenter B).FullSubcategory →
            FPdimCat ℂ M ≤ FPdimCat ℂ S.FullSubcategory) := by
  obtain ⟨-, -, B₀, _, _, _, _, _, _, F, _, -, _, _, hF, -, hB, hmin⟩ :=
    exists_anisotropic_functor.{0, u, 0, u₁} ℂ (E := B)
  obtain ⟨M, _, _, _, _, _, _, ι, _, _, _, hM, hd, hd'⟩ := exists_nondegenerate_of_anisotropic hB
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, F ⋙ ι, inferInstance, inferInstance, inferInstance, hM,
    fun Q _ _ _ _ _ _ Φ _ _ _ S _ _ h => ?_⟩
  let Ψ : B ⥤ S.FullSubcategory := S.lift Φ h
  let _ : Ψ.Monoidal := SubcategoryLift.monoidal S Φ h
  let _ : Ψ.Braided := ⟨fun X Y => ObjectProperty.hom_ext _ (Functor.Braided.braided (F := Φ) X Y)⟩
  have : Ψ.Additive := SubcategoryLift.additive S Φ h
  have : Ψ.Linear ℂ := SubcategoryLift.linear S Φ h
  have h1 := hmin S.FullSubcategory Ψ
  exact ⟨by linarith, fun h2 => (hd' (isTannakian_mugerCenter_of_functor F hF h2)).trans h1⟩

end FurtherProofs.EmergentFermions
