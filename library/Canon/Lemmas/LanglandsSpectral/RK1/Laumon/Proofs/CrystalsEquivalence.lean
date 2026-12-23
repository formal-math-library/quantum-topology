import Canon.Lemmas.CategoryTheory.Localization.UniversalMorphism
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.Assembly
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.ExtendedFamilies
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.ForgottenComplexes

/-!
# Crystals on a smooth scheme are the derived category of D-modules, over forgetting

Let `u` identify the derived categories of schemes with the sheaves on their stacks, agreeing on
K-flat complexes with the inverse images at lifted points.  Then on a smooth separated scheme of
finite type the sheaves on the de Rham prestack of the stack are the derived category of
D-modules, and pullback from it forgets the connection.

## Main results

* `LanglandsSpectral.RankOne.exists_crystals_equivalence`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SmoothCrystals ClassicalLanglands
open SSet.Truncated (mapHomotopyCategory)
open AlgebraicGeometry.Scheme.Modules (qcProp)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k]

variable {E : SSet.{u + 1}} {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (qcsSchemes k)} (h : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
  (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
  (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
  (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) (D : DiscreteHomotopy k)
  {u : ∀ X : (qcsSchemes k).FullSubcategory, (Scheme.familyValue q X : SSet.{u + 1}) ⟶
    (Prestack.QCoh (F.obj X.obj) : SSet.{u + 1})}

variable (hu : ∀ X, InfinityCat.IsEquivalence (u X))
  (hsingle : ∀ (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
    (Λ₀ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X.obj)),
    IsExtendedInverseImage (smoothStackMap F η) c D Λ₀ →
    ∀ (X : (smoothSeparatedFiniteType k).FullSubcategory)
      (s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X),
      s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj
          (P := smoothSeparatedFiniteType k)) X).ι = nerveMap (Scheme.KFlatTuple.single X) →
      AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj X.obj))
        (h.modelLocalization (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X) ≫
          u (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X) ≫
            (Prestack.QCoh (F.obj X.obj)).ι)
        (s₀ ≫ Λ₀ X))
  (X : (smoothSeparatedFiniteType k).FullSubcategory) [X.obj.left.IsSeparated]
  [CompactSpace X.obj.left] [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]

include hη hsingle in
/-- **Crystals are D-modules over forgetting the connection.** -/
theorem exists_crystals_equivalence
    [HasDerivedCategory.{u + 1} (DModule X.obj)] {s : F.obj X.obj ⟶ deRham (F.obj X.obj)}
    (hs : IsToDeRham s) :
    ∃ Λ : DerivedCategory (DModule X.obj) ≌
        hoFunctor.obj (QCoh (deRham (F.obj X.obj)) : SSet.{u + 1}),
      Nonempty (Λ.functor ⋙ (hoFunctor.map (underlyingPullback s)).toFunctor ⋙
          (homotopyEquivalenceOfScheme h (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X)
            (hu _)).functor ≅
        (forgetQuasicoherent X.obj).mapDerivedCategory) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c⟩ := CocartesianLifts.nonempty (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))
    fun A {_} f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f
  let η' := smoothStackMap F η
  have hη' : ∀ Z, IsUniversalMapTo IsDerivedStack (η'.app Z) := fun Z => hη Z.obj
  obtain ⟨Φ₀, Λ₀, hΦ₀, he₀⟩ := exists_isFamilyOver_qcoh_smooth η'
    (fun R S φ hφ Z hZ hR =>
      (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 Z hZ hR).2.2.2.1) c D hη'
  obtain ⟨Φ, Λd, -, hext, hloc⟩ := exists_isCrystalPointComparison_of_single η' hη' fun _ hΛ Z =>
    exists_isLocalizationAt_single_of_isExtendedCrystal η' hη' hΛ Z
  have hfp := isForgetfulSquare_of_isExtendedCrystal η' hη' hext ⟨Φ₀, hΦ₀, he₀⟩ X hs
  obtain ⟨LD, hLD⟩ := hloc X
  let Y := qcsScheme (smoothSeparatedFiniteType_le_qcsSchemes (k := k)) X
  have : Quasicategory (DMod (F.obj X.obj) : SSet.{u + 1}) := quasicategory_qcoh _
  have : Quasicategory (QCoh (F.obj X.obj) : SSet.{u + 1}) := quasicategory_qcoh _
  have := h.quasicategory_derivedQCoh Y
  -- the equivalence
  let H : CochainComplex (DModule X.obj) ℤ ⥤
      hoFunctor.obj (QCoh (deRham (F.obj X.obj)) : SSet.{u + 1}) :=
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map LD)
  let W := HomologicalComplex.quasiIso (DModule X.obj) (ComplexShape.up ℤ)
  have : (isQuasicoherentDModule X.obj).ι.PreservesHomology :=
    { preservesKernels := fun {_ _} _ => (isQuasicoherentDModule X.obj).preservesKernels_ι _
      preservesCokernels := fun {_ _} _ => (isQuasicoherentDModule X.obj).preservesCokernels_ι _ }
  have hW : qcQuasiIso X.obj = W := by
    ext K L f
    exact (HomologicalComplex.mem_quasiIso_iff _).trans
      ((HomologicalComplex.quasiIso_map_iff_of_preservesHomology f
        (isQuasicoherentDModule X.obj).ι).trans (HomologicalComplex.mem_quasiIso_iff _).symm)
  have hH : H.IsLocalization W :=
    hW ▸ isLocalization_nerveToHo_comp (isLocalizationAt_mem_of_isLocalization hLD.1)
  let Λ := Localization.uniq (DerivedCategory.Q (C := DModule X.obj)) H W
  let eΛ : DerivedCategory.Q ⋙ Λ.functor ≅ H := Localization.compUniqFunctor _ _ _
  refine ⟨Λ, ?_⟩
  obtain ⟨-, sD, i, ⟨φ⟩, hsD, hnat⟩ := hLD
  let U := (hoFunctor.map (underlyingPullback s)).toFunctor
  let eY := (homotopyEquivalenceOfScheme h Y (hu Y)).functor
  let fc := (forgetQuasicoherent X.obj).mapHomologicalComplex (ComplexShape.up ℤ)
  let a : i ≅ fromKFlat X.obj :=
    Functor.fullyFaithfulCancelRight (qcInclusion X.obj) (φ ≪≫ (fromKFlatIso X.obj).symm)
  -- on K-flat complexes
  obtain ⟨e₁⟩ := nonempty_iso_forget_kFlat h F η D hu hsingle X ⟨Φ₀, hΦ₀, he₀⟩ hfp hsD
    (l := nerveMap i ≫ LD) ((congrArg (AreNaturallyEquivalentOver _ · _)
      (Category.assoc _ _ _)).mpr hnat)
  rw [hoFunctor.map_comp] at e₁
  let e : fromKFlat X.obj ⋙ (H ⋙ U ⋙ eY) ≅ fromKFlat X.obj ⋙ (fc ⋙ DerivedCategory.Q) :=
    Functor.isoWhiskerRight a.symm _ ≪≫
      Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap i).symm)
        (mapHomotopyCategory ((truncation 2).map LD) ⋙ U ⋙ eY) ≪≫ e₁
  have hF : W.IsInvertedBy (H ⋙ U ⋙ eY) := fun K K' f hf => by
    have := Localization.inverts H W f hf
    change IsIso (eY.map (U.map (H.map f)))
    infer_instance
  have hG : W.IsInvertedBy (fc ⋙ DerivedCategory.Q) := fun K K' f hf => by
    have : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff _).1 hf
    exact Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (fc.map f)
      ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance)
  obtain ⟨R, S, r, t, -, hr, ht⟩ := exists_kFlatResolution_zigzag (X := X.obj)
  obtain ⟨eC⟩ := Localization.nonempty_iso_of_resolution hF hG r t
    (fun K => hW ▸ hr K) (fun K => hW ▸ ht K) e
  exact ⟨Localization.liftNatIso DerivedCategory.Q W (DerivedCategory.Q ⋙ Λ.functor ⋙ U ⋙ eY)
    (DerivedCategory.Q ⋙ (forgetQuasicoherent X.obj).mapDerivedCategory) _ _
    (Functor.isoWhiskerRight eΛ (U ⋙ eY) ≪≫ eC ≪≫
      (forgetQuasicoherent X.obj).mapDerivedCategoryFactors.symm)⟩

end LanglandsSpectral.RankOne

end
