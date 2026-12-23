/-
The image of a fully faithful product-keeping functor between multifusion categories.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.Subfactor.HasDualsIn
import Canon.Lemmas.TensorCat.SimpleDual
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The essential image of a functor that keeps products

A fully faithful functor between multifusion categories that keeps the unit and products up to
isomorphism, no coherence being given, has a multifusion category as essential image: it is
additive, so the image is closed under direct sums and summands, and the dual of a simple object
of the image is the simple object that a nonzero coevaluation in the source singles out.

* `HigherFusion.additive_of_full_faithful`: fully faithful functors are additive.
* `HigherFusion.exists_finTensorCat_essImage`: the essential image.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace HigherFusion

universe v u v' u'

/-- A fully faithful functor from a category with binary direct sums and a zero object is
additive. -/
theorem additive_of_full_faithful {B : Type u} [Category.{v} B] [Preadditive B] [HasZeroObject B]
    [HasBinaryBiproducts B] {Z : Type u'} [Category.{v'} Z] [Preadditive Z] (F : B ⥤ Z) [F.Full]
    [F.Faithful] : F.Additive := by
  open ZeroObject in
  have h0 : IsZero (F.obj (0 : B)) := by
    rw [IsZero.iff_id_eq_zero]
    obtain ⟨w, hw⟩ := F.map_surjective (0 : F.obj (0 : B) ⟶ F.obj 0)
    rw [← F.map_id, ← hw, (isZero_zero B).eq_of_src (𝟙 _) w]
  have : F.PreservesZeroMorphisms := ⟨fun X Y => by
    open ZeroObject in
    rw [show (0 : X ⟶ Y) = (0 : X ⟶ 0) ≫ (0 : (0 : B) ⟶ Y) from zero_comp.symm, F.map_comp,
      h0.eq_of_tgt (F.map (0 : X ⟶ 0)) 0, zero_comp]⟩
  have : PreservesBinaryBiproducts F := ⟨fun {X Y} => ⟨fun {b} hb => by
    refine ⟨isBinaryBilimitOfTotal _ ?_⟩
    obtain ⟨w, hw⟩ := F.map_surjective
      (F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr)
    have hl : b.inl ≫ w = b.inl := F.map_injective (by
      rw [F.map_comp, hw, Preadditive.comp_add]
      simp only [← F.map_comp_assoc, b.inl_fst, b.inl_snd, F.map_id, F.map_zero, zero_comp,
        Category.id_comp, add_zero])
    have hr : b.inr ≫ w = b.inr := F.map_injective (by
      rw [F.map_comp, hw, Preadditive.comp_add]
      simp only [← F.map_comp_assoc, b.inr_fst, b.inr_snd, F.map_id, F.map_zero, zero_comp,
        Category.id_comp, zero_add])
    have h1 : w = 𝟙 b.pt := by
      refine (Category.id_comp w).symm.trans ?_
      rw [← IsBilimit.binary_total hb, Preadditive.add_comp, Category.assoc, Category.assoc, hl, hr]
    calc _ = F.map w := hw.symm
      _ = 𝟙 (F.obj b.pt) := by rw [h1, F.map_id]⟩⟩
  exact F.additive_of_preservesBinaryBiproducts

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  {Z : Type 1} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]

/-- A nonzero morphism into a product in the image has a nonzero component at a simple summand
of the second factor. -/
theorem exists_simple_component [MonoidalPreadditive Z] [IsLocallyFinite ℂ Z] [IsSemisimple Z]
    {K : ObjectProperty Z} [K.IsStableUnderRetracts] {V : Z} (hV : K V) (G : Z ⥤ Z) [G.Additive]
    {A : Z} (g : A ⟶ G.obj V) (hg : g ≠ 0) :
    ∃ S : Z, K S ∧ Simple S ∧ ∃ g' : A ⟶ G.obj S, g' ≠ 0 := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ :=
    SemisimpleAbelian.exists_bicone_fullSubcategory K (fun X => Simple X) ⟨V, hV⟩
      (exists_bicone_simple ℂ V)
  by_contra hc
  push Not at hc
  refine hg ?_
  have e : 𝟙 V = ∑ i, (φ.hom ≫ b.π i).hom ≫ (b.ι i ≫ φ.inv).hom := by
    refine (congrArg InducedCategory.Hom.hom φ.hom_inv_id).symm.trans ?_
    rw [show φ.hom ≫ φ.inv = φ.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ φ.inv by
      rw [IsBilimit.total hb, Category.id_comp], Preadditive.sum_comp, Preadditive.comp_sum,
      SemisimpleAbelian.fullSubcategory_sum_hom]
    simp
  rw [← Category.comp_id g, ← G.map_id, e, G.map_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine ((congrArg (g ≫ ·) (G.map_comp _ _)).trans (Category.assoc _ _ _).symm).trans ?_
  exact (congrArg (· ≫ _) (hc (S i).obj (S i).property (hS i) _)).trans zero_comp

variable [hB : IsMultifusion ℂ B] [hZ : IsMultifusion ℂ Z]

/-- Simple objects of the image have their duals in it. -/
theorem hasDualsIn_essImage_of_simple (F : B ⥤ Z) [F.Full] [F.Faithful] [F.Additive]
    [F.essImage.IsStableUnderRetracts] (h₁ : Nonempty (F.obj (𝟙_ B) ≅ 𝟙_ Z))
    (hm : ∀ X Y, Nonempty (F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)) {W : Z} [Simple W]
    (hW : F.essImage W) : Subfactor.HasDualsIn F.essImage W := by
  have : MonoidalPreadditive Z := hZ.monoidalPreadditiveB
  have : MonoidalPreadditive B := hB.monoidalPreadditiveB
  let := IsLocallyFinite.toAbelian ℂ Z
  obtain ⟨rB⟩ := hB.rigid
  obtain ⟨rZ⟩ := hZ.rigid
  obtain ⟨X, ⟨e⟩⟩ := hW
  obtain ⟨i₁⟩ := h₁
  have hX : 𝟙 X ≠ 0 := fun h => id_nonzero W (by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← F.map_id, h, F.map_zero, zero_comp,
      comp_zero])
  constructor
  · have hη : η_ X Xᘁ ≠ 0 := fun h => hX (by
      rw [← cancel_epi (λ_ X).hom, ← cancel_mono (ρ_ X).inv, comp_zero, zero_comp]
      simpa [h] using (ExactPairing.evaluation_coevaluation X Xᘁ).symm)
    obtain ⟨m⟩ := hm X Xᘁ
    let g : 𝟙_ Z ⟶ (tensorLeft W).obj (F.obj Xᘁ) :=
      i₁.inv ≫ F.map (η_ X Xᘁ) ≫ m.hom ≫ e.hom ▷ _
    have hg : g ≠ 0 := fun h => hη (F.map_injective (by
      rw [F.map_zero, ← cancel_epi i₁.inv, ← cancel_mono m.hom, ← cancel_mono (e.hom ▷ F.obj Xᘁ)]
      simpa [g] using h))
    obtain ⟨S, hS, hSs, g', hg'⟩ := exists_simple_component (F.obj_mem_essImage Xᘁ) _ g hg
    have : Simple (Wᘁ) := IsMultitensor.simple_of_exactPairing ℂ W Wᘁ
    let φ := (tensorLeftHomEquiv (𝟙_ Z) W (Wᘁ) S).symm g'
    have hφ : φ ≠ 0 := fun h => hg' (by
      refine ((tensorLeftHomEquiv (𝟙_ Z) W (Wᘁ) S).apply_symm_apply g').symm.trans ?_
      change tensorLeftHomEquiv _ _ _ _ φ = 0
      simp [h, tensorLeftHomEquiv])
    have : IsIso ((ρ_ (Wᘁ)).inv ≫ φ) := isIso_of_hom_simple (fun h => hφ (by
      rw [← cancel_epi (ρ_ (Wᘁ)).inv, h, comp_zero]))
    exact ⟨Wᘁ, F.essImage.prop_of_iso (asIso ((ρ_ (Wᘁ)).inv ≫ φ)).symm hS, ⟨inferInstance⟩⟩
  · have hη : η_ (ᘁX) X ≠ 0 := fun h => hX (by
      rw [← cancel_epi (ρ_ X).hom, ← cancel_mono (λ_ X).inv, comp_zero, zero_comp]
      simpa [h] using (ExactPairing.coevaluation_evaluation (ᘁX) X).symm)
    obtain ⟨m⟩ := hm (ᘁX) X
    let g : 𝟙_ Z ⟶ (tensorRight W).obj (F.obj (ᘁX)) :=
      i₁.inv ≫ F.map (η_ (ᘁX) X) ≫ m.hom ≫ _ ◁ e.hom
    have hg : g ≠ 0 := fun h => hη (F.map_injective (by
      rw [F.map_zero, ← cancel_epi i₁.inv, ← cancel_mono m.hom, ← cancel_mono (F.obj (ᘁX) ◁ e.hom)]
      simpa [g] using h))
    obtain ⟨S, hS, hSs, g', hg'⟩ := exists_simple_component (F.obj_mem_essImage (ᘁX)) _ g hg
    have : Simple (ᘁW) := IsMultitensor.simple_of_exactPairing_right ℂ (ᘁW) W
    let φ := (tensorRightHomEquiv (𝟙_ Z) (ᘁW) W S).symm g'
    have hφ : φ ≠ 0 := fun h => hg' (by
      refine ((tensorRightHomEquiv (𝟙_ Z) (ᘁW) W S).apply_symm_apply g').symm.trans ?_
      change tensorRightHomEquiv _ _ _ _ φ = 0
      simp [h, tensorRightHomEquiv])
    have : IsIso ((λ_ (ᘁW)).inv ≫ φ) := isIso_of_hom_simple (fun h => hφ (by
      rw [← cancel_epi (λ_ (ᘁW)).inv, h, comp_zero]))
    exact ⟨ᘁW, F.essImage.prop_of_iso (asIso ((λ_ (ᘁW)).inv ≫ φ)).symm hS, ⟨inferInstance⟩⟩

/-- **The essential image of a fully faithful functor that keeps products is multifusion**, and
fusion where the unit is not zero. -/
theorem exists_finTensorCat_essImage (F : B ⥤ Z) [F.Full] [F.Faithful]
    (h₁ : Nonempty (F.obj (𝟙_ B) ≅ 𝟙_ Z))
    (hm : ∀ X Y, Nonempty (F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)) :
    ∃ (S : FinTensorCat.{0, 0, 1} ℂ) (ι : S.carrier ⥤ Z) (_ : ι.Monoidal),
      IsMultifusion ℂ S.carrier ∧ ι.Additive ∧ ι.Linear ℂ ∧ ι.Full ∧ ι.Faithful ∧
        ι.essImage = F.essImage ∧ (¬ IsZero (𝟙_ B) → IsFusionCat S) := by
  have : MonoidalPreadditive Z := hZ.monoidalPreadditiveB
  have : MonoidalLinear ℂ Z := hZ.monoidalLinear
  let := IsLocallyFinite.toAbelian ℂ B
  let := IsLocallyFinite.toAbelian ℂ Z
  have : HasFiniteBiproducts B := IsLocallyFinite.hasFiniteBiproducts ℂ B
  have : HasFiniteBiproducts Z := IsLocallyFinite.hasFiniteBiproducts ℂ Z
  have := additive_of_full_faithful F
  have := isStableUnderRetracts_essImage F
  have : F.essImage.IsMonoidal :=
    { prop_unit := ⟨𝟙_ B, h₁⟩
      prop_tensor := fun X Y ⟨a, ⟨ea⟩⟩ ⟨b, ⟨eb⟩⟩ =>
        ⟨a ⊗ b, ⟨(hm a b).some ≪≫ (ea ⊗ᵢ eb)⟩⟩ }
  have : PreservesFiniteProducts F := inferInstance
  have : F.essImage.IsClosedUnderFiniteProducts := ⟨fun J _ => inferInstance⟩
  let K := F.essImage
  have hd : ∀ W : Z, K W → Subfactor.HasDualsIn K W := fun W hW => by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ :=
      SemisimpleAbelian.exists_bicone_fullSubcategory K (fun X => Simple X) ⟨W, hW⟩
        (exists_bicone_simple ℂ W)
    have hs : ∀ i, Subfactor.HasDualsIn K (S i).obj := fun i =>
      haveI := hS i
      hasDualsIn_essImage_of_simple F h₁ hm (S i).property
    let ψ : W ≅ ⨁ fun i => (S i).obj :=
      K.ι.mapIso φ ≪≫ biproduct.uniqueUpToIso _ (isBilimitOfPreserves K.ι hb)
    exact Subfactor.hasDualsIn_of_retract K ⟨ψ.hom, ψ.inv, ψ.hom_inv_id⟩
      (Subfactor.hasDualsIn_biproduct K _ hs)
  obtain ⟨r⟩ := Subfactor.nonempty_rigidCategory_fullSubcategory K hd
  have hS := SemisimpleAbelian.isMultifusion_fullSubcategory ℂ K ⟨r⟩
  let S : FinTensorCat.{0, 0, 1} ℂ :=
    { carrier := K.FullSubcategory
      isFiniteAbelian := inferInstance
      tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid ℂ K.FullSubcategory ⟨r⟩
      rigid := ⟨r⟩ }
  refine ⟨S, K.ι, inferInstance, hS, inferInstance, inferInstance, inferInstance, inferInstance,
    funext fun W => propext ⟨?_, fun hW => ⟨⟨W, hW⟩, ⟨Iso.refl W⟩⟩⟩, fun h0 => ⟨hS, fun h => h0 ?_⟩⟩
  · rintro ⟨A, ⟨i⟩⟩
    exact K.prop_of_iso i A.property
  · obtain ⟨i⟩ := h₁
    have hz : IsZero (𝟙_ Z) := Functor.map_isZero K.ι h
    rw [IsZero.iff_id_eq_zero]
    exact F.map_injective ((hz.of_iso i).eq_of_src _ _)

end HigherFusion

end
