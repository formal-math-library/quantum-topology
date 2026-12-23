import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.ScalarPullback
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.ExtendedFamilies
import Canon.Lemmas.LanglandsSpectral.RK1.Kernel.SingleTupleForget
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.LiftedSchemeStacks
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.AffinePushforwardHomotopy

/-!
# Pullback to a smooth scheme forgets the action on K-flat complexes

Let a functor on crystals belong to the functor that forgets the action of differential operators on
tuples of complexes.  Then it does so on K-flat complexes.

## Main results

* `LanglandsSpectral.RankOne.areNaturallyEquivalent_forget_kFlat`
* `LanglandsSpectral.RankOne.nonempty_iso_forget_kFlat`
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

/-- Pullback forgets the action on K-flat complexes, for any functor on them that belongs to the
functor on tuples. -/
theorem areNaturallyEquivalent_forget_kFlat {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    {X : P.FullSubcategory} {Y : Prestack k} {q : Y ⟶ deRham Y}
    {Λ : (dModuleOver X).toSSet ⟶ DModTensor Y} {Λ₀ : kFlatFibre X ⟶ QCohTensor Y}
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod Y}
    {m : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ QCoh Y}
    (hq : IsForgetfulSquare q Λ Λ₀)
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre (DModuleTuple.proj (P := P)) X).ι = nerveMap (DModuleTuple.single X))
    (hnat : AreNaturallyEquivalentOver (qcohProj (deRham Y)) (l ≫ (DMod Y).ι) (s ≫ Λ))
    {s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X}
    (hs₀ : s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      nerveMap (Scheme.KFlatTuple.single X))
    (h₀ : AreNaturallyEquivalentOver (qcohProj Y) (m ≫ (QCoh Y).ι) (s₀ ≫ Λ₀)) :
    AreNaturallyEquivalent (l ≫ underlyingPullback q)
      (nerveMap (underlyingKFlat X.obj) ≫ m) := by
  obtain ⟨v, hv, hvn⟩ := hq
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hpY := (isSymmetricMonoidal_qcohProj hM Y).isCoCartesianFibration
  have := hpY.1
  have hvs : s ≫ v = nerveMap (underlyingKFlat X.obj) ≫ s₀ := by
    refine (cancel_mono (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι).1 ?_
    rw [Category.assoc, hv, reassoc_of% hs, Category.assoc, hs₀]
    exact congrArg nerveMap (single_comp_forget_tuple X)
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right
    (pullback q) (pullback_proj q) hnat
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left s hvn
  rw [reassoc_of% hvs] at h₂
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (underlyingKFlat X.obj)) h₀
  simp only [Category.assoc] at h₁ h₂ h₃
  have hover := CatTransfer.areNaturallyEquivalentOver_trans hpY h₁
    (CatTransfer.areNaturallyEquivalentOver_trans hpY h₂
      (CatTransfer.areNaturallyEquivalentOver_symm hpY h₃))
  have e₁ : (l ≫ underlyingPullback q) ≫ (QCoh Y).ι = l ≫ (DMod Y).ι ≫ pullback q := by
    simp only [Category.assoc, underlyingPullback, Subcomplex.lift_ι]
  have e₂ : (nerveMap (underlyingKFlat X.obj) ≫ m) ≫ (QCoh Y).ι =
      nerveMap (underlyingKFlat X.obj) ≫ m ≫ (QCoh Y).ι := Category.assoc _ _ _
  rw [← e₁, ← e₂] at hover
  have hp : ∀ {Z : SSet.{u + 1}} (f : Z ⟶ (QCoh Y : SSet.{u + 1})),
      (f ≫ (QCoh Y).ι) ≫ qcohProj Y = SSet.const (NFin.pt.{u + 1} 1) := fun f => by
    rw [Category.assoc, InfinityCat.fibre_ι_comp, comp_const]
  have key := hover.lift_fibre (hp _) (hp _)
  have l₁ : ∀ {Z : SSet.{u + 1}} (f : Z ⟶ (QCoh Y : SSet.{u + 1})),
      Subcomplex.lift _ (range_le_fibre _ _ _ (hp f)) = f := fun f =>
    (cancel_mono (QCoh Y).ι).1 (Subcomplex.lift_ι _ _)
  rwa [l₁, l₁] at key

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

include hsingle in
/-- **Pullback forgets the action on K-flat complexes**, in derived categories, for any functor on
them that belongs to a functor on tuples. -/
theorem nonempty_iso_forget_kFlat
    {c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k))}
    {Λ₀ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X.obj)}
    (hΛ₀ : IsExtendedInverseImage (smoothStackMap F η) c D Λ₀)
    {s : F.obj X.obj ⟶ deRham (F.obj X.obj)} {Λ : (dModuleOver X).toSSet ⟶ DModTensor (F.obj X.obj)}
    (hs : IsForgetfulSquare s Λ (Λ₀ X))
    {sD : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hsD : sD ≫ (operatorFibre (DModuleTuple.proj (P := smoothSeparatedFiniteType k)) X).ι =
      nerveMap (DModuleTuple.single X))
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X.obj)}
    (hl : AreNaturallyEquivalentOver (qcohProj (deRham (F.obj X.obj)))
      (l ≫ (DMod (F.obj X.obj)).ι) (sD ≫ Λ)) :
    Nonempty (nerveToHo ⋙ (hoFunctor.map l).toFunctor ⋙
        (hoFunctor.map (underlyingPullback s)).toFunctor ⋙
          (homotopyEquivalenceOfScheme h (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X)
            (hu _)).functor ≅
      fromKFlat X.obj ⋙ (forgetQuasicoherent X.obj).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) := by
  let Y := qcsScheme (smoothSeparatedFiniteType_le_qcsSchemes (k := k)) X
  have : Quasicategory (DMod (F.obj X.obj) : SSet.{u + 1}) := quasicategory_qcoh _
  have : Quasicategory (QCoh (F.obj X.obj) : SSet.{u + 1}) := quasicategory_qcoh _
  have := h.quasicategory_derivedQCoh Y
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      kFlatFibre X, s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj
        (P := smoothSeparatedFiniteType k)) X).ι = nerveMap (Scheme.KFlatTuple.single X) := by
    have hsingle : nerveMap (Scheme.KFlatTuple.single X) ≫
        operatorToBase (Scheme.KFlatTuple.proj.{u} (P := smoothSeparatedFiniteType k)) =
          SSet.const (nerveEquiv.symm (op X)) := by
      ext d σ
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
    exact ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hsingle), Subcomplex.lift_ι _ _⟩
  let m : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      (QCoh (F.obj X.obj) : SSet.{u + 1}) := h.modelLocalization Y ≫ u Y
  obtain ⟨η₁⟩ := (areNaturallyEquivalent_forget_kFlat (m := m) hs hsD hl hs₀
    ((congrArg (AreNaturallyEquivalentOver _ · (s₀ ≫ Λ₀ X)) (Category.assoc _ _ _)).mpr
      (hsingle c Λ₀ hΛ₀ X s₀ hs₀))).nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at η₁
  obtain ⟨e₂⟩ := h.nonempty_kFlatToHo_comp_homotopyEquivalence Y
  have := isEquivalence_hoFunctor_map (hu Y)
  let eY := (homotopyEquivalenceOfScheme h Y (hu Y)).functor
  let fc := (forgetQuasicoherent X.obj).mapHomologicalComplex (ComplexShape.up ℤ)
  let i₀ := X.obj.left.hasQuasicoherentTerms.lift (Scheme.isKFlatQuasicoherent X.obj.left).ι
    (fun K => K.property.1) ⋙ Scheme.Modules.fromQuasicoherentTerms X.obj.left
  let φ₀ : i₀ ⋙ (qcProp X.obj.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (Scheme.isKFlatQuasicoherent X.obj.left).ι :=
    NatIso.ofComponents fun _ => HomologicalComplex.Hom.isoOfComponents fun _ => Iso.refl _
  let φfc : fromKFlat X.obj ⋙ fc ≅ underlyingKFlat X.obj ⋙ i₀ :=
    Functor.fullyFaithfulCancelRight
      ((qcProp X.obj.left).ι.mapHomologicalComplex (ComplexShape.up ℤ))
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (fromKFlat X.obj) (NatIso.ofComponents fun _ =>
          HomologicalComplex.Hom.isoOfComponents fun _ => Iso.refl _ :
            fc ⋙ (qcProp X.obj.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
              qcInclusion X.obj ⋙ forgetActionComplex X.obj) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (fromKFlatIso X.obj) (forgetActionComplex X.obj) ≪≫
        (Functor.isoWhiskerLeft (underlyingKFlat X.obj) φ₀).symm)
  let e₃ : nerveToHo ⋙ (hoFunctor.map m).toFunctor ⋙ eY ≅
      Scheme.Modules.kFlatToDerived X.obj.left := by
    refine eqToIso ?_ ≪≫ (Functor.isoWhiskerLeft (h.kFlatToHo Y)
      (Functor.isoWhiskerRight (hoFunctor.map (u Y)).toFunctor.asEquivalence.unitIso.symm
        (h.homotopyEquivalence Y).functor ≪≫ Functor.leftUnitor _)) ≪≫ e₂
    simp only [m, hoFunctor.map_comp]
    rfl
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft nerveToHo η₁ ≪≫
      Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap (underlyingKFlat X.obj)))
        (mapHomotopyCategory ((truncation 2).map m))) eY ≪≫
    Functor.isoWhiskerLeft (underlyingKFlat X.obj) e₃ ≪≫
    (Functor.isoWhiskerRight φfc DerivedCategory.Q).symm⟩

end LanglandsSpectral.RankOne

end
