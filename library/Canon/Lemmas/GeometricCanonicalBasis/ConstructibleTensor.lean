import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleComplex
import Canon.Lemmas.GeometricCanonicalBasis.KFlatResolution
import Canon.Lemmas.GeometricCanonicalBasis.Support
import Canon.Lemmas.GeometricCanonicalBasis.TensorFunctor

/-!
# Tensor products of constructible complexes

On a noetherian scheme the derived tensor product of two constructible complexes exists and is
constructible.

By dévissage it suffices to consider two constructible sheaves. They are free of finite rank on the
members of weakly étale coverings of the strata of a stratification, and there the tensor product is
one free sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedCategory HomologicalComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.symmetricCategory AdicSheaf.monoidalPreadditive AdicSheaf.pullbackMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

noncomputable section

/-- A complex comes from one sheaf if its inverse images along the members of a family of morphisms
that detects zero sheaves do. -/
theorem exists_iso_singleFunctor_obj {ι : Type*} {Z : ι → Scheme.{u}} (i : ∀ j, Z j ⟶ X)
    (hi : ∀ F : AdicSheaf ℓ X, (∀ j, IsZero ((AdicSheaf.pullback ℓ (i j)).obj F)) → IsZero F)
    {K : DerivedCategory (AdicSheaf ℓ X)}
    (h : ∀ j, ∃ A, Nonempty ((AdicSheaf.pullback ℓ (i j)).mapDerivedCategory.obj K ≅
      (singleFunctor _ 0).obj A)) :
    ∃ F : AdicSheaf ℓ X, Nonempty (K ≅ (singleFunctor _ 0).obj F) := by
  have hK (n : ℤ) (hn : n ≠ 0) : IsZero ((homologyFunctor _ n).obj K) := hi _ fun j ↦ by
    obtain ⟨A, ⟨e⟩⟩ := h j
    exact (isZero_homology_single A hn).of_iso
      ((mapDerivedCategoryHomologyIso (AdicSheaf.pullback ℓ (i j)) n).symm.app K ≪≫
        (homologyFunctor _ n).mapIso e)
  have := (DerivedCategory.isGE_iff K 0).2 fun n hn ↦ hK n hn.ne
  have := (DerivedCategory.isLE_iff K 0).2 fun n hn ↦ hK n hn.ne'
  exact exists_iso_singleFunctor_obj_of_isGE_of_isLE K 0

/-- If a complex and its inverse image come from one sheaf each, then the second sheaf is the
inverse image of the first. -/
def pullbackIsoOfSingle (f : Y ⟶ X) {K : DerivedCategory (AdicSheaf ℓ X)} {F : AdicSheaf ℓ X}
    {A : AdicSheaf ℓ Y} (e : K ≅ (singleFunctor _ 0).obj F)
    (e' : (AdicSheaf.pullback ℓ f).mapDerivedCategory.obj K ≅ (singleFunctor _ 0).obj A) :
    (AdicSheaf.pullback ℓ f).obj F ≅ A :=
  (singleFunctor _ 0).preimageIso
    (((AdicSheaf.pullback ℓ f).mapDerivedCategorySingleFunctor 0).symm.app F ≪≫
      (AdicSheaf.pullback ℓ f).mapDerivedCategory.mapIso e.symm ≪≫ e')

/-- A sheaf is zero if its inverse images on the members of a weakly étale covering are zero. -/
theorem isZero_of_coversTop {J : Type*} {V : J → X.ProEt}
    (hV : (Scheme.ProEt.topology X).CoversTop V) {F : AdicSheaf ℓ X}
    (h : ∀ j, IsZero ((AdicSheaf.pullback ℓ (V j).hom).obj F)) : IsZero F :=
  isZero_of_forall_subsingleton fun _ ↦ ⟨⊤, trivial, fun W _ ↦
    ⟨fun s t ↦ F.isSheaf.isSeparated W _ (hV W) s t fun U _ ⟨j, ⟨g⟩⟩ ↦
      ((isZero_pullback_hom_iff (V j)).1 (h j) U g).elim _ _⟩⟩

/-- A sheaf with a local basis over a weakly étale scheme has a free inverse image there. -/
theorem exists_iso_free_of_freeSieve {F : AdicSheaf ℓ X} {U V : X.ProEt} {f : V ⟶ U}
    (h : freeSieve F U f) : ∃ (I : Type (u + 1)) (_ : Finite I),
      Nonempty ((AdicSheaf.pullback ℓ V.hom).obj F ≅ SheafOfModules.free I) := by
  obtain ⟨n, e, he⟩ := h
  have h : Nonempty (F.over V ≅ SheafOfModules.free (ULift.{u + 1} (Fin n))) :=
    (nonempty_over_iso_free_iff (M := F)).2 ⟨_, he.reindex Equiv.ulift⟩
  exact ⟨_, inferInstance, (nonempty_over_iff_pullback V _).1 h⟩

/-- Two lisse sheaves are free of finite rank on the members of one weakly étale covering. -/
theorem exists_coversTop_free {F G : AdicSheaf ℓ X} (hF : F.IsLisse) (hG : G.IsLisse) :
    ∃ (J : Type (u + 1)) (V : J → X.ProEt), (Scheme.ProEt.topology X).CoversTop V ∧
      ∀ j, (∃ (I : Type (u + 1)) (_ : Finite I),
        Nonempty ((AdicSheaf.pullback ℓ (V j).hom).obj F ≅ SheafOfModules.free I)) ∧
        ∃ (I : Type (u + 1)) (_ : Finite I),
          Nonempty ((AdicSheaf.pullback ℓ (V j).hom).obj G ≅ SheafOfModules.free I) := by
  rw [isLisse_iff_forall_mem] at hF hG
  let P (H : AdicSheaf ℓ X) (V : X.ProEt) : Prop := ∃ (I : Type (u + 1)) (_ : Finite I),
    Nonempty ((AdicSheaf.pullback ℓ V.hom).obj H ≅ SheafOfModules.free I)
  refine ⟨{V // P F V ∧ P G V}, Subtype.val, fun U ↦ GrothendieckTopology.superset_covering _ ?_
    ((Scheme.ProEt.topology X).intersection_covering (hF U) (hG U)), fun V ↦ V.2⟩
  rintro W f ⟨hf, hf'⟩
  exact ⟨⟨W, exists_iso_free_of_freeSieve hf, exists_iso_free_of_freeSieve hf'⟩, ⟨𝟙 W⟩⟩

variable {Q : CochainComplex (AdicSheaf ℓ X) ℤ} (hQ : Q.IsKFlat)

/-- The derived tensor product of a free sheaf of finite rank with a free sheaf is a free sheaf. -/
def derivedTensorSingleFreeIso {I I' : Type (u + 1)} [Finite I]
    (e : DerivedCategory.Q.obj Q ≅ (singleFunctor _ 0).obj (SheafOfModules.free I')) :
    (derivedTensor hQ).obj ((singleFunctor _ 0).obj (SheafOfModules.free I)) ≅
      (singleFunctor _ 0).obj (SheafOfModules.free (Σ _ : I, I')) :=
  have : HasCoproducts.{u + 1} (AdicSheaf ℓ X) := inferInstance
  PreservesCoproduct.iso (singleFunctor _ 0 ⋙ derivedTensor hQ)
      (fun _ : I ↦ SheafOfModules.unit (coefficientSheaf ℓ X)) ≪≫
    Sigma.mapIso (fun _ ↦ (derivedTensorFactors hQ).app _ ≪≫
      DerivedCategory.Q.mapIso (HomologicalComplex.leftUnitor Q) ≪≫ e) ≪≫
    (PreservesCoproduct.iso (singleFunctor _ 0) (fun _ : I ↦ SheafOfModules.free I')).symm ≪≫
    (singleFunctor _ 0).mapIso
      (sigmaSigmaIso (C := AdicSheaf ℓ X) (fun _ : I ↦ I') fun _ _ ↦ SheafOfModules.unit _)

variable [NoetherianSpace X]

/-- The derived tensor product of two constructible sheaves is a constructible sheaf. -/
theorem exists_iso_derivedTensor_singleFunctor {F G : AdicSheaf ℓ X} (hF : F.IsConstructible)
    (hG : G.IsConstructible) (hQ' : ∀ {Y : Scheme.{u}} (f : Y ⟶ X), CochainComplex.IsKFlat
      (((AdicSheaf.pullback ℓ f).mapHomologicalComplex (.up ℤ)).obj Q))
    (e : DerivedCategory.Q.obj Q ≅ (singleFunctor _ 0).obj G) :
    ∃ H : AdicSheaf ℓ X, H.IsConstructible ∧ Nonempty
      ((derivedTensor hQ).obj ((singleFunctor _ 0).obj F) ≅ (singleFunctor _ 0).obj H) := by
  obtain ⟨ι, hι, Z, i, hi, hZ, hc, hF, hG⟩ := exists_stratification hF hG
  have (j : ι) : NoetherianSpace (Z j) := (i j).isEmbedding.isInducing.noetherianSpace
  choose J V hV h using fun j ↦ exists_coversTop_free (hF j) (hG j)
  have h (j : ι) (k : J j) : ∃ (I : Type (u + 1)) (_ : Finite I), Nonempty ((AdicSheaf.pullback ℓ
      ((V j k).hom ≫ i j)).mapDerivedCategory.obj
        ((derivedTensor hQ).obj ((singleFunctor _ 0).obj F)) ≅
      (singleFunctor _ 0).obj (SheafOfModules.free I)) := by
    obtain ⟨⟨I, hI, ⟨a⟩⟩, I', hI', ⟨b⟩⟩ := h j k
    let f := (V j k).hom ≫ i j
    let Φ := (AdicSheaf.pullback ℓ f).mapDerivedCategorySingleFunctor 0
    let a' := (AdicSheaf.pullbackComp ℓ (V j k).hom (i j)).symm.app F ≪≫ a
    let b' := (AdicSheaf.pullbackComp ℓ (V j k).hom (i j)).symm.app G ≪≫ b
    exact ⟨Σ _ : I, I', inferInstance,
      ⟨(derivedTensorExchange hQ (AdicSheaf.pullback ℓ f) (hQ' f)).app _ ≪≫
        (derivedTensor (hQ' f)).mapIso (Φ.app F ≪≫ (singleFunctor _ 0).mapIso a') ≪≫
        derivedTensorSingleFreeIso (hQ' f)
          ((AdicSheaf.pullback ℓ f).mapDerivedCategoryFactors.symm.app Q ≪≫
            (AdicSheaf.pullback ℓ f).mapDerivedCategory.mapIso e ≪≫ Φ.app G ≪≫
              (singleFunctor _ 0).mapIso b')⟩⟩
  obtain ⟨H, ⟨e'⟩⟩ := exists_iso_singleFunctor_obj (fun p : Σ j, J j ↦ (V p.1 p.2).hom ≫ i p.1)
    (fun F hF ↦ isZero_of_finite i hc fun j ↦
      isZero_of_coversTop (hV j) fun k ↦ (isZero_pullback_comp_iff _ _).1 (hF ⟨j, k⟩)) fun p ↦ by
        obtain ⟨I, -, h⟩ := h p.1 p.2
        exact ⟨_, h⟩
  refine ⟨H, isConstructible_of_finite i hc fun j ↦ isLisse_iff_pullback.2
    ⟨J j, V j, hV j, fun k ↦ ?_⟩, ⟨e'⟩⟩
  obtain ⟨I, hI, ⟨c⟩⟩ := h j k
  exact ⟨I, hI, ⟨(AdicSheaf.pullbackComp ℓ (V j k).hom (i j)).app H ≪≫ pullbackIsoOfSingle _ e' c⟩⟩

/-- Dévissage: the derived tensor product with a K-flat complex takes constructible complexes to
constructible complexes if it does so for constructible sheaves. -/
theorem exists_iso_derivedTensor_obj (h : ∀ F : AdicSheaf ℓ X, F.IsConstructible →
      ∃ M : AdicComplex ℓ X, M.IsConstructible ∧
        Nonempty (M.obj ≅ (derivedTensor hQ).obj ((singleFunctor _ 0).obj F)))
    {K : AdicComplex ℓ X} (hK : K.IsConstructible) : ∃ M : AdicComplex ℓ X,
      M.IsConstructible ∧ Nonempty (M.obj ≅ (derivedTensor hQ).obj K.obj) := by
  let P : ObjectProperty (DerivedCategory (AdicSheaf ℓ X)) :=
    (ObjectProperty.map AdicComplex.IsConstructible Plus.ι).inverseImage (derivedTensor hQ)
  have : ObjectProperty.IsClosedUnderIsomorphisms (AdicSheaf.IsConstructible (ℓ := ℓ) (X := X)) :=
    ⟨fun e h ↦ isConstructible_of_iso e h⟩
  obtain ⟨a, ha⟩ := K.property
  have : K.obj.IsGE a := ⟨ha.1⟩
  obtain ⟨⟨b, hb⟩, hK⟩ := hK
  have : K.obj.IsLE b := ⟨hb.1⟩
  exact prop_of_homology_mem P AdicSheaf.IsConstructible
    (fun n F hF ↦ P.prop_of_iso (((singleFunctors _).shiftIso (-n) n 0 (by lia)).app F)
      (P.le_shift (-n) _ (h F hF))) K.obj a b fun i _ _ ↦ hK i

/-- On a noetherian scheme the derived tensor product of two constructible complexes exists and is
constructible. -/
theorem AdicComplex.IsConstructible.exists_isTensorProduct {K L : AdicComplex ℓ X}
    (hK : K.IsConstructible) (hL : L.IsConstructible) :
    ∃ M : AdicComplex ℓ X, M.IsConstructible ∧ K.IsTensorProduct L M := by
  obtain ⟨a, ha⟩ := hK.1
  obtain ⟨b, hb⟩ := hL.1
  have : K.obj.IsLE a := ⟨ha.1⟩
  have : L.obj.IsLE b := ⟨hb.1⟩
  obtain ⟨R, -, hR, -, ⟨r⟩⟩ := AdicComplex.exists_isKFlat K a
  obtain ⟨Q, -, hQ, -, ⟨q⟩⟩ := AdicComplex.exists_isKFlat L b
  obtain ⟨M, hM, ⟨m⟩⟩ := exists_iso_derivedTensor_obj hQ (fun F hF ↦ by
    let S := (Plus.singleFunctor (AdicSheaf ℓ X) 0).obj F
    have : S.obj.IsLE 0 := inferInstanceAs ((Plus.ι.obj S).IsLE 0)
    obtain ⟨P, -, hP, hP', ⟨p⟩⟩ := AdicComplex.exists_isKFlat S 0
    obtain ⟨M, hM, ⟨m⟩⟩ := exists_iso_derivedTensor_obj hP (fun G hG ↦ by
      obtain ⟨H, hH, ⟨e⟩⟩ := exists_iso_derivedTensor_singleFunctor hP hG hF hP' p
      exact ⟨_, isConstructible_single hH 0, ⟨e.symm⟩⟩) hL
    exact ⟨M, hM, ⟨m ≪≫ (derivedTensor hP).mapIso q.symm ≪≫ (derivedTensorFactors hP).app Q ≪≫
      DerivedCategory.Q.mapIso (tensorComplexBraiding Q P) ≪≫
        (derivedTensorFactors hQ).symm.app P ≪≫ (derivedTensor hQ).mapIso p⟩⟩) hK
  exact ⟨M, hM, R, Q, hR, hQ, ⟨r⟩, ⟨q⟩, ⟨(derivedTensorFactors hQ).symm.app R ≪≫
    (derivedTensor hQ).mapIso r ≪≫ m.symm⟩⟩

end

end ComparisonTheorems.GeometricCanonicalBasis
