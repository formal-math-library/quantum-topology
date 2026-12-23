/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Components
import Canon.Lemmas.TensorCat.UnitarySubcategory
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicUnique

/-!
# A super Witt class has one completely anisotropic category

Let `C` and `D` be braided fusion categories with Müger centre `sVec` in which every connected étale
algebra is isomorphic to the unit object.  If they have the same class in the super Witt group, they
are equivalent (Davydov, Nikshych and Ostrik 2013, §5).

* `TensorCat.exists_condensable_FPdimCat_le`: a braided functor from `Z` to the Drinfeld centre of
  `A` gives a connected étale algebra `E` of `Z` with `FPdim Z ≤ FPdim A * FPdim E`.
* `TensorCat.exists_condensable_of_isRelativeCenter`: a relative centre `Z` has a connected étale
  algebra `E` with `FPdim Z ≤ 2 * FPdim(E)²`.
* `TensorCat.SuperBraidedFusionCat.isBraidedEquivalent_of_superClass_eq`: the braided equivalence.
* `HigherFusion.SVectNondegenerate.nonempty_hom_of_anisotropic`: the equivalence compatible with the
  identifications of the Müger centres.
-/

universe u v v₁ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section Centre

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- A braided functor from `Z` to the Drinfeld centre of a fusion category `A` gives a connected
étale algebra `E` of `Z` with `FPdim Z ≤ FPdim A * FPdim E`. -/
theorem exists_condensable_FPdimCat_le {Z : Type u} [Category.{v₁} Z] [Preadditive Z] [Linear k Z]
    [MonoidalCategory Z] [BraidedCategory Z] [IsFusion k Z] {A : Type u₃} [Category.{v₁} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] (ι : Z ⥤ DrinfeldCenter A) [ι.Braided] [ι.Additive] [ι.Linear k] :
    ∃ (E : Z) (_ : MonObj E), IsCondensable k E ∧ FPdimCat k Z ≤ FPdimCat k A * FPdim E := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Z)
  obtain ⟨E, _, hE, hdim⟩ := exists_condensable_of_central k ι
  refine ⟨E, inferInstance, hE, ?_⟩
  let F := ι ⋙ DrinfeldCenter.forget A
  have := IsLocallyFinite.hasFiniteBiproducts k Z
  have : HasBinaryBiproducts Z := hasBinaryBiproducts_of_finite_biproducts Z
  let P : ObjectProperty A := fun Y => ∃ X : Z, Nonempty (Retract Y (F.obj X))
  have hP : IsThickMonoidal P := isThickMonoidal_retract_obj F
  have hfus : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  have hF : ∀ X, P (F.obj X) := fun X => ⟨X, ⟨Retract.refl _⟩⟩
  let _ : (P.lift F hF).Monoidal := SubcategoryLift.monoidal P F hF
  have : (P.lift F hF).Additive := SubcategoryLift.additive P F hF
  have : (P.lift F hF).Linear k := SubcategoryLift.linear P F hF
  have h1 : FPdimCat k Z = FPdimCat k P.FullSubcategory * FPdim E :=
    FPdimCat_eq_mul_FPdim_of_surjective k (P.lift F hF) E (fun X => (hdim X).trans
      (finrank_hom_fullSubcategory k P ((P.lift F hF).obj X) (𝟙_ _)).symm) fun Y _ => by
        obtain ⟨X, ⟨r⟩⟩ := Y.property
        refine ⟨X, ObjectProperty.homMk r.r, fun h => id_nonzero Y (ObjectProperty.hom_ext _ ?_)⟩
        have h1 : r.r = 0 := congrArg InducedCategory.Hom.hom h
        exact r.retract.symm.trans (h1 ▸ comp_zero)
  exact h1.trans_le (mul_le_mul_of_nonneg_right (FPdimCat_le_of_fullyFaithful k P.ι)
    (FrobeniusPerron.FPdim_nonneg E))

/-- A relative centre `Z` over super vector spaces has a connected étale algebra `E` with
`FPdim Z ≤ 2 * FPdim(E)²`. -/
theorem exists_condensable_of_isRelativeCenter {Z : Type u} [Category.{v} Z] [Preadditive Z]
    [Linear k Z] [MonoidalCategory Z] [BraidedCategory Z] [IsFusion k Z]
    {f : (SuperVec k).1 ⥤ Z} [f.Braided] (h : IsSuperWittEquivalent.IsRelativeCenter k f) :
    ∃ (E : Z) (_ : MonObj E), IsCondensable k E ∧ FPdimCat k Z ≤ 2 * FPdim E ^ 2 := by
  obtain ⟨A, _, _, _, _, _, _, _, ι, _, _, _, _, _, -, -, -, -, hd⟩ := h.exists_centerEmbedding
  obtain ⟨E, _, hE, hle⟩ := exists_condensable_FPdimCat_le k ι
  have h := FPdimCat_pos k Z
  refine ⟨E, inferInstance, hE, le_of_mul_le_mul_left ?_ h⟩
  calc FPdimCat k Z * FPdimCat k Z ≤ (FPdimCat k A * FPdim E) ^ 2 := by
        rw [sq]; exact mul_self_le_mul_self h.le hle
    _ = FPdimCat k Z * (2 * FPdim E ^ 2) := by rw [mul_pow, ← hd]; ring

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {A : Type u₃} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]

/-- Two completely anisotropic braided fusion categories with centralizing braided functors to a
centre `Z(A)` are braided equivalent after reversing the braiding of one of them, if `(FPdim A)²` is
at most the product of their dimensions. -/
theorem isBraidedEquivalent_of_centralizing_of_anisotropic_of_le
    (i : C ⥤ DrinfeldCenter A) [i.Braided] [i.Additive] [i.Linear k]
    (j : D ⥤ DrinfeldCenter A) [j.Braided] [j.Additive] [j.Linear k]
    (hC : ∀ (E : C) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ C))
    (hD : ∀ (E : D) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ D))
    (hcomm : ∀ (X : C) (Y : D), Centralize (i.obj X) (j.obj Y))
    (hdim : FPdimCat k A ^ 2 ≤ FPdimCat k C * FPdimCat k D) :
    IsBraidedEquivalent k (RevBraided D) C := by
  have hne : 𝟙 (𝟙_ A) ≠ 0 := by
    have := IsFusion.simple_unit k A
    exact id_nonzero _
  have := full_central_of_anisotropic k i hC
  have := full_central_of_anisotropic k j hD
  have := faithful_of_monoidal k (i ⋙ DrinfeldCenter.forget A) hne
  have := faithful_of_monoidal k (j ⋙ DrinfeldCenter.forget A) hne
  refine isBraidedEquivalent_of_centralizing_of_anisotropic k i j hC hD hcomm
    (le_antisymm ?_ hdim)
  rw [sq]
  exact mul_le_mul (FPdimCat_le_of_fullyFaithful k (i ⋙ DrinfeldCenter.forget A))
    (FPdimCat_le_of_fullyFaithful k (j ⋙ DrinfeldCenter.forget A))
    (zero_le_one.trans (one_le_FPdimCat_of_isFusion k D))
    (zero_le_one.trans (one_le_FPdimCat_of_isFusion k A))

end Centre

namespace SuperBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory embBraided
  isFusion embAdditive embLinear embFull embFaithful

open scoped CategoryTheory.Obj

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- **A super Witt class has one completely anisotropic category**: two categories over super vector
spaces with the same class in which every connected étale algebra is the unit object are braided
equivalent. -/
theorem isBraidedEquivalent_of_superClass_eq {C D : SuperBraidedFusionCat.{v, v} k}
    (h : superClass C = superClass D)
    (hC : ∀ (E : C.Obj) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ C.Obj))
    (hD : ∀ (E : D.Obj) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ D.Obj)) :
    IsBraidedEquivalent k C.Obj D.Obj := by
  obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C D.reverse
  obtain ⟨Q, hQ⟩ := exists_isSuperTensorProduct D D.reverse
  have h₁ : superClass P = 1 := by
    rw [superClass_eq_mul hP, h, ← superClass_eq_mul hQ]
    exact superClass_eq_one (isRelativeCenter_of_isSuperTensorProduct_reverse hQ)
  rw [superClass, ← Con.coe_one, Con.eq] at h₁
  obtain ⟨_, ⟨Z₁, rfl, hZ₁⟩, _, ⟨Z₂, rfl, hZ₂⟩, h₂⟩ := h₁
  rw [one_mul, BraidedClass.mk_mul_mk_eq_iff] at h₂
  obtain ⟨A, _, _, _, _, _, _, _, ι, _, _, _, _, _, -, -, -, -, hA⟩ := hZ₂.exists_centerEmbedding
  obtain ⟨F, _, _, _, _, _, F', _, _, _, _, _, hF, -, -⟩ := h₂.exists_pair
  obtain ⟨G, _, _, _, _, _, G', _, _, _, _, _, hG, -, -⟩ := hP.exists_pair
  obtain ⟨E, _, hE, hle⟩ := exists_condensable_of_isRelativeCenter k hZ₁
  have hL : IsCondensable k ((F' ⋙ ι).obj E) := isCondensable_map E k (F' ⋙ ι) hE
  have := hL.1
  have hFL : ∀ X, Centralize ((F ⋙ ι).obj X) ((F' ⋙ ι).obj E) := fun X => (hF X E).map ι
  obtain ⟨U, R, _, hR⟩ := CentralMod.exists_component k ((F' ⋙ ι).obj E) hL
  let Φ : P.Obj ⥤ DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    CentralMod.central (F ⋙ ι) hFL ⋙ componentCenter R
  have hZA : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hl : FPdim ((F' ⋙ ι).obj E) = FPdim E := by
    let _ := IsLocallyFinite.toAbelian k (DrinfeldCenter A)
    let _ := IsLocallyFinite.toAbelian k Z₁.Obj
    have := preservesFiniteLimits_of_isSemisimple k (F' ⋙ ι)
    have := preservesFiniteColimits_of_isSemisimple k (F' ⋙ ι)
    exact FrobeniusPerron.FPdim_map_obj k k (F' ⋙ ι) E
  have hpos : 0 < FPdim E ^ 2 := by linarith [one_le_FPdimCat_of_isFusion k Z₁.Obj]
  refine ((isBraidedEquivalent_revBraided_revBraided (C := D.Obj)).trans
    (isBraidedEquivalent_of_centralizing_of_anisotropic_of_le (D := D.reverse.Obj) k (G ⋙ Φ)
      (G' ⋙ Φ) hC (forall_isCondensable_iso_unit_revBraided (C := D.Obj) hD)
      (fun X Y => (hG X Y).map Φ) ?_)).symm
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← hP.two_mul_FPdimCat k, ← mul_pow, ← hl, hR, ← hA, h₂.two_mul_FPdimCat k, hl]
  nlinarith [one_le_FPdimCat_of_isFusion k P.Obj]

end SuperBraidedFusionCat

end TensorCat

namespace HigherFusion.SVectNondegenerate

open TensorCat

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.isFusion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Uniqueness of the completely anisotropic category in a super Witt class**: two categories with
the same class in which every connected étale algebra is the unit object are equivalent, compatibly
with the identifications of their Müger centres. -/
theorem nonempty_hom_of_anisotropic {A B : SVectNondegenerate k} (h : A.superClass = B.superClass)
    (hA : ∀ (E : A.carrier) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ A.carrier))
    (hB : ∀ (E : B.carrier) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ B.carrier)) :
    Nonempty (A ⟶ B) := by
  have eA := (exists_isBraidedEquivalent_superBraidedFusionCat A.essImage_embedding).choose_spec
  have eB := (exists_isBraidedEquivalent_superBraidedFusionCat B.essImage_embedding).choose_spec
  obtain ⟨H, _, hH, _⟩ := (eA.symm.trans
    (SuperBraidedFusionCat.isBraidedEquivalent_of_superClass_eq h
      (fun E _ hE => eA.forall_isCondensable_iso_unit hA E hE)
      (fun E _ hE => eB.forall_isCondensable_iso_unit hB E hE))).trans eB
  have := hH.additive
  have := hH.linear
  obtain ⟨i⟩ := nonempty_map_fermionLine_iso_of_isEquivalence A.essImage_embedding
    B.essImage_embedding H
  obtain ⟨e, he⟩ := SuperVec.exists_monoidal_natIso (A.embedding ⋙ H) B.embedding i
  exact ⟨{ functor := H
           equivalence := ⟨inferInstance, inferInstance, inferInstance⟩
           iso := e
           isMonoidal := he }⟩

end HigherFusion.SVectNondegenerate
