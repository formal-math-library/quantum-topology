/-
Transparent algebras of a braided fusion category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.MaximalAlgebra
import Canon.Lemmas.TensorCat.UnitarySubcategory
import Canon.Lemmas.TensorCat.WittGroup.CenterCancellation
import Canon.Lemmas.TensorCat.WittGroup.Products

/-!
# Transparent algebras

An object of a braided fusion category is transparent when it centralizes every object.

* `FurtherProofs.EmergentFermions.centralize_of_finrank_eq`: the algebra that represents the maps
  to the unit object after a braided functor is transparent.
* `FurtherProofs.EmergentFermions.exists_isCondensable_transparent`: there is a largest
  transparent connected étale algebra.
* `FurtherProofs.EmergentFermions.le_FPdimCat_of_transparent`: no braided functor goes to a
  smaller category than that of the modules over it.
-/

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped CategoryTheory.Obj

universe w v u v' u'

namespace FurtherProofs.EmergentFermions

section Centralize

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {D : Type u'}
  [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- An object that represents `X ↦ Hom (F X, T)` for a braided functor `F` and an object `T` that
centralizes the images of `F` centralizes every object with a left dual. -/
theorem centralize_of_injective (F : C ⥤ D) [F.Braided] {T : D}
    (hT : ∀ X, Centralize T (F.obj X)) {R : C} (e : F.obj R ⟶ T)
    (he : ∀ X, Function.Injective fun g : X ⟶ R => F.map g ≫ e) (Y Z : C) [ExactPairing Z Y] :
    Centralize R Y := by
  refine (tensorRightHomEquiv (R ⊗ Y) Z Y R).symm.injective (he _ ?_)
  have h1 {W : C} (g : W ⟶ R ⊗ Y) : F.map ((tensorRightHomEquiv W Z Y R).symm g) ≫ e =
      Functor.OplaxMonoidal.δ F W Z ≫ (F.map g ≫ Functor.OplaxMonoidal.δ F R Y ≫
        e ▷ F.obj Y) ▷ F.obj Z ≫ (α_ _ _ _).hom ≫ T ◁ (Functor.LaxMonoidal.μ F Y Z ≫
          F.map (ε_ Z Y) ≫ Functor.OplaxMonoidal.η F) ≫ (ρ_ _).hom := by
    change F.map (g ▷ Z ≫ (α_ R Y Z).hom ≫ R ◁ ε_ Z Y ≫ (ρ_ R).hom) ≫ e = _
    simp only [F.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality]
  have h2 : F.map ((β_ R Y).hom ≫ (β_ Y R).hom) ≫ Functor.OplaxMonoidal.δ F R Y ≫ e ▷ F.obj Y =
      F.map (𝟙 _) ≫ Functor.OplaxMonoidal.δ F R Y ≫ e ▷ F.obj Y := by
    have h3 := doubleBraiding_naturality_left e (F.obj Y)
    rw [hT, Category.comp_id] at h3
    rw [map_doubleBraiding, F.map_id, Category.id_comp, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Category.assoc, ← h3]
  exact (h1 _).trans (h2 ▸ (h1 _).symm)

end Centralize

variable (k : Type w) [Field k] [IsAlgClosed k] {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] [IsFusion k B]

/-- **The algebra of a braided functor is transparent.** -/
theorem centralize_of_finrank_eq {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear k Q]
    [MonoidalCategory Q] [BraidedCategory Q] [IsFusion k Q] (F : B ⥤ Q) [F.Braided] [F.Additive]
    [F.Linear k] {A : B}
    (hA : ∀ X : B, Module.finrank k (X ⟶ A) = Module.finrank k (F.obj X ⟶ 𝟙_ Q)) (Y : B) :
    Centralize A Y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsLocallyFinite.hasKernels k B
  have := fun X Y : B => IsLocallyFinite.finite_hom (k := k) X Y
  have := fun X Y : Q => IsLocallyFinite.finite_hom (k := k) X Y
  let _ := IsMultitensor.rigidCategory k B
  obtain ⟨R, ψ, hψ, hnat⟩ := exists_bijective_of_isSemisimple k F (𝟙_ Q)
  have he : ∀ X, (fun g : X ⟶ R => F.map g ≫ ψ R (𝟙 R)) = ψ X := fun X => funext fun g => by
    rw [← hnat, Category.comp_id]
  have hR := centralize_of_injective F (fun X => centralize_unit_left (F.obj X)) (ψ R (𝟙 R))
    (fun X => he X ▸ (hψ X).1) Y (ᘁY : B)
  -- the simple summands of `A` are summands of `R`
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k A
  refine (Centralize.of_isBilimit hb fun i => ?_).of_iso_left e.symm
  have := hS i
  have h1 : 0 < Module.finrank k (S i ⟶ A) := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨b.ι i ≫ e.inv, fun h => id_nonzero (S i) (by
      rw [← bicone_ι_π_self b i, ← Category.comp_id (b.ι i), ← e.inv_hom_id, ← Category.assoc, h]
      simp)⟩
  rw [hA] at h1
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h1
  obtain ⟨g, rfl⟩ := (hψ (S i)).2 f
  have hg : g ≠ 0 := by
    rintro rfl
    refine hf ?_
    rw [← congrFun (he (S i)) 0]
    simp
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k R) hg
  exact hR.of_retract ⟨g, r, hr⟩

/-- Some transparent connected étale algebra has the largest dimension. -/
theorem exists_isCondensable_transparent :
    ∃ (T : B) (_ : MonObj T), IsCondensable k T ∧ (∀ Y, Centralize T Y) ∧
      ∀ (A : B) [MonObj A], IsCondensable k A → (∀ Y, Centralize A Y) → FPdim A ≤ FPdim T := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have : IsFusion k (mugerCenter B).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (mugerCenter B)
  obtain ⟨T, _, hT, hmax⟩ :=
    HigherFusion.exists_isCondensable_maximal k (C := (mugerCenter B).FullSubcategory)
  refine ⟨(mugerCenter B).ι.obj T, inferInstance, isCondensable_map T k (mugerCenter B).ι hT,
    (mugerCenter_iff B).1 T.property, fun A _ hA hAt => ?_⟩
  have hA' : mugerCenter B A := (mugerCenter_iff B).2 hAt
  let _ := monObjFullSubcategory (mugerCenter B) A hA'
  have h := hmax ⟨A, hA'⟩ ⟨⟨ObjectProperty.hom_ext _ ?_⟩, ?_, ?_⟩
  · rwa [FPdim_fullSubcategory k (mugerCenter B), FPdim_fullSubcategory k (mugerCenter B)] at h
  · exact hA.1.mul_comm
  · obtain ⟨s, h1, h2, h3⟩ := hA.2.1
    exact ⟨ObjectProperty.homMk s, ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2,
      ObjectProperty.hom_ext _ h3⟩
  · exact (finrank_hom_fullSubcategory k (mugerCenter B) _ _).trans hA.2.2

/-- A braided functor goes to a category that is not smaller than the quotient of `B` by a largest
transparent algebra. -/
theorem le_FPdimCat_of_transparent [CharZero k] {A : B}
    (hmax : ∀ (A' : B) [MonObj A'], IsCondensable k A' → (∀ Y, Centralize A' Y) →
      FPdim A' ≤ FPdim A) {r : ℝ} (hr : FPdimCat k B = r * FPdim A)
    {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
    [BraidedCategory Q] [IsFusion k Q] (F : B ⥤ Q) [F.Braided] [F.Additive] [F.Linear k] :
    r ≤ FPdimCat k Q := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsMultitensor.monoidalLinear (k := k) (C := B)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Q)
  have := IsMultitensor.monoidalLinear (k := k) (C := Q)
  have := IsLocallyFinite.hasFiniteBiproducts k B
  have : HasBinaryBiproducts B := hasBinaryBiproducts_of_finite_biproducts B
  let P : ObjectProperty Q := fun Y => ∃ X : B, Nonempty (Retract Y (F.obj X))
  have hP : IsThickMonoidal P := isThickMonoidal_retract_obj F
  have hfus : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  let F' : B ⥤ P.FullSubcategory := P.lift F fun X => ⟨X, ⟨Retract.refl _⟩⟩
  let _ : F'.Monoidal := SubcategoryLift.monoidal P F _
  let _ : F'.Braided := ⟨fun X Y => ObjectProperty.hom_ext _ (Functor.Braided.braided (F := F) X Y)⟩
  have : F'.Additive := SubcategoryLift.additive P F _
  have : F'.Linear k := SubcategoryLift.linear P F _
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P.FullSubcategory)
  have := IsMultitensor.monoidalLinear (k := k) (C := P.FullSubcategory)
  let G : B ⥤ DrinfeldCenter P.FullSubcategory := F' ⋙ DrinfeldCenter.ofBraided P.FullSubcategory
  have : (G ⋙ DrinfeldCenter.forget P.FullSubcategory).Additive := inferInstanceAs F'.Additive
  have : (G ⋙ DrinfeldCenter.forget P.FullSubcategory).Linear k := inferInstanceAs (F'.Linear k)
  obtain ⟨K, _, hK, hKF⟩ := exists_condensable_of_central k G
  have h1 := FPdimCat_eq_mul_FPdim_of_surjective k F' K hKF fun Y _ => by
    obtain ⟨X, ⟨t⟩⟩ := Y.property
    refine ⟨X, ObjectProperty.homMk t.r, fun h => id_nonzero Y (ObjectProperty.hom_ext _ ?_)⟩
    have h2 : t.r = 0 := congrArg InducedCategory.Hom.hom h
    exact t.retract.symm.trans (h2 ▸ comp_zero)
  have h2 := hmax K hK (centralize_of_finrank_eq k F' hKF)
  have h3 : FPdimCat k P.FullSubcategory ≤ FPdimCat k Q := FPdimCat_le_of_fullyFaithful k P.ι
  have h4 : 0 < FPdim A := (FrobeniusPerron.FPdim_nonneg A).lt_of_ne fun h => by
    rw [← h, mul_zero] at hr
    exact (zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion k B)).ne' hr
  refine (le_of_mul_le_mul_right ?_ h4).trans h3
  rw [← hr, h1]
  exact mul_le_mul_of_nonneg_left h2
    (zero_le_one.trans (one_le_FPdimCat_of_isFusion k P.FullSubcategory))

end FurtherProofs.EmergentFermions
