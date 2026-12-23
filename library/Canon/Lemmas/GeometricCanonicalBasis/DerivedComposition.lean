import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.GeometricCanonicalBasis.DerivedTriangle
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedComp

/-!
# Natural transformations between compositions of right derived functors

The right derived functor of a composition `F ⋙ G` is the composition of the right derived functors
if `F` takes complexes of injective objects to complexes that compute the right derived functor of
`G`. So a natural transformation `F ⋙ G ⟶ H` induces one of right derived functors.

## Main definitions

* `PreservesAcyclic F G`: the condition on `F` and `G`.
* `derivedCompositionMap`: the natural transformation of right derived functors.

## Main results

* `isIso_derivedMap_iff`: this transformation on maps that come from maps of complexes.
* `derivedCompositionMap_assoc`: the associativity law.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E'] [Abelian C]
  [Abelian D] [Abelian E] [Abelian E'] [HasDerivedCategory C] [HasDerivedCategory D]
  [HasDerivedCategory E] [HasDerivedCategory E'] [EnoughInjectives C] [EnoughInjectives D]

section Composition

variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

/-- The functor `F` takes complexes of injective objects to complexes that compute the right derived
functor of `G`. -/
class PreservesAcyclic : Prop where
  isIso (K : HomotopyCategory.Plus (InjectiveObject C)) :
    IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)))

omit [HasDerivedCategory C] [EnoughInjectives C] in
instance [F.PreservesInjectiveObjects] : PreservesAcyclic F G where
  isIso K :=
    have (n : ℤ) : Injective ((F.mapHomotopyCategoryPlus.obj
        ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)).obj.as.X n) :=
      F.injective_obj (((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K).obj.as.X n)
    inferInstance

variable {F G} in
omit [HasDerivedCategory C] [EnoughInjectives C] in
/-- It suffices that `F` takes injective objects to a class of objects that is adapted to `G`. -/
theorem preservesAcyclic_of_isAcyclicClass [PreservesFiniteLimits G] {P : ObjectProperty D}
    (hG : G.IsAcyclicClass P) (hF : ∀ (I : C) [Injective I], P (F.obj I)) :
    PreservesAcyclic F G where
  isIso K := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
    exact hG.isIso_rightDerivedFunctorPlusUnit_app
      (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K))
        fun n ↦ hF ((K.obj.X n).obj)

/-- The comparison morphism from the composition of two functors to the composition of their right
derived functors. -/
def compositionUnit : F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶
    Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  F.mapHomotopyCategoryPlus.whiskerLeft G.rightDerivedFunctorPlusUnit ≫
    Functor.whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus

instance [h : PreservesAcyclic F G] :
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (compositionUnit F G) (HomotopyCategory.Plus.quasiIso C) := by
  refine (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    fun X ↦ ?_
  have h₁ := h.isIso X
  have h₂ : IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)) := inferInstance
  dsimp [compositionUnit]
  infer_instance

end Composition

section Map

variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive]
  (ρ : F ⋙ G ⟶ H)

/-- A natural transformation `F ⋙ G ⟶ H` induces one on bounded below complexes up to homotopy. -/
def compositionMap :
    F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus ⟶ H.mapHomotopyCategoryPlus :=
  (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl _)).hom ≫ mapHomotopyCategoryPlusMap ρ

omit [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C]
  [EnoughInjectives D] in
/-- The induced transformation is given by the values of `ρ` on the terms of the complexes. -/
theorem compositionMap_app_hom (K : HomotopyCategory.Plus C) :
    ((compositionMap ρ).app K).hom = (HomotopyCategory.quotient E (.up ℤ)).map
      ((NatTrans.mapHomologicalComplex ρ (.up ℤ)).app K.obj.as) := by
  refine ((HomotopyCategory.quotient E (.up ℤ)).map_comp _ _).symm.trans (congrArg _ ?_)
  ext n
  exact Category.id_comp _

variable [PreservesAcyclic F G]

/-- A natural transformation `F ⋙ G ⟶ H` induces one of right derived functors. -/
def derivedCompositionMap :
    F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⟶ H.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatTrans _ _ (compositionUnit F G) H.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C) (Functor.whiskerRight (compositionMap ρ) Plus.Qh)

/-- The transformation of right derived functors extends the one on complexes. -/
theorem isCompExtension_derivedCompositionMap :
    IsCompExtension F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
      H.rightDerivedFunctorPlusUnit (compositionMap ρ) (derivedCompositionMap ρ) := fun K ↦
  (Category.assoc _ _ _).symm.trans (Functor.rightDerivedNatTrans_app _ _ (compositionUnit F G)
    H.rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso C)
      (Functor.whiskerRight (compositionMap ρ) Plus.Qh) K)

/-- The transformation of right derived functors given by an isomorphism is an isomorphism. -/
instance [IsIso ρ] (X : Plus C) : IsIso ((derivedCompositionMap ρ).app X) := by
  let I := (injectiveQh C).objPreimage X
  let K := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I
  rw [← NatTrans.isIso_app_iff_of_iso _ ((injectiveQh C).objObjPreimageIso X)]
  have h₁ : IsIso (F.rightDerivedFunctorPlusUnit.app K) := inferInstance
  have h₂ : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K)) :=
    PreservesAcyclic.isIso I
  have h₃ : IsIso (H.rightDerivedFunctorPlusUnit.app K) := inferInstance
  have h₄ : IsIso ((compositionMap ρ).app K) := by
    have (n : ℤ) : IsIso (((NatTrans.mapHomologicalComplex ρ (.up ℤ)).app K.obj.as).f n) :=
      inferInstanceAs (IsIso (ρ.app _))
    have : IsIso ((NatTrans.mapHomologicalComplex ρ (.up ℤ)).app K.obj.as) :=
      HomologicalComplex.Hom.isIso_of_components _
    have : IsIso ((HomotopyCategory.Plus.ι E).map ((compositionMap ρ).app K)) :=
      (congrArg IsIso (compositionMap_app_hom ρ K)).mpr
        (Functor.map_isIso (HomotopyCategory.quotient E (.up ℤ)) _)
    exact isIso_of_fully_faithful (HomotopyCategory.Plus.ι E) _
  have h := isCompExtension_derivedCompositionMap ρ K
  rw [← Category.assoc] at h
  exact IsIso.of_isIso_fac_left h

variable {M M' : HomotopyCategory.Plus D} {N N' : HomotopyCategory.Plus C}

/-- The map of right derived functors given by a map of complexes `M ⟶ F N`. -/
def derivedMap (φ : M ⟶ F.mapHomotopyCategoryPlus.obj N) :
    G.rightDerivedFunctorPlus.obj (Plus.Qh.obj M) ⟶ H.rightDerivedFunctorPlus.obj (Plus.Qh.obj N) :=
  G.rightDerivedFunctorPlus.map (Plus.Qh.map φ ≫ F.rightDerivedFunctorPlusUnit.app N) ≫
    (derivedCompositionMap ρ).app _

/-- The map of right derived functors is given by the map on the complexes. -/
theorem unit_comp_derivedMap (φ : M ⟶ F.mapHomotopyCategoryPlus.obj N) :
    G.rightDerivedFunctorPlusUnit.app M ≫ derivedMap ρ φ =
      Plus.Qh.map (G.mapHomotopyCategoryPlus.map φ ≫ (compositionMap ρ).app N) ≫
        H.rightDerivedFunctorPlusUnit.app N := by
  have h₁ := G.rightDerivedFunctorPlusUnit.naturality φ
  rw [derivedMap, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (Plus.Qh.map (G.mapHomotopyCategoryPlus.map φ) ≫ ·)
    (isCompExtension_derivedCompositionMap ρ N)

/-- If the complexes compute the right derived functors, then so does the map on them. -/
theorem isIso_derivedMap_iff (φ : M ⟶ F.mapHomotopyCategoryPlus.obj N)
    [IsIso (G.rightDerivedFunctorPlusUnit.app M)] [IsIso (H.rightDerivedFunctorPlusUnit.app N)] :
    IsIso (derivedMap ρ φ) ↔
      IsIso (Plus.Qh.map (G.mapHomotopyCategoryPlus.map φ ≫ (compositionMap ρ).app N)) := by
  rw [← isIso_comp_left_iff (G.rightDerivedFunctorPlusUnit.app M), unit_comp_derivedMap]
  exact isIso_comp_right_iff _ (H.rightDerivedFunctorPlusUnit.app N)

/-- The maps of right derived functors for quasi-isomorphic maps of complexes. -/
theorem isIso_derivedMap_iff_of_comp_eq {φ : M ⟶ F.mapHomotopyCategoryPlus.obj N}
    {φ' : M' ⟶ F.mapHomotopyCategoryPlus.obj N'} (s : M ⟶ M') (t : N ⟶ N') [IsIso (Plus.Qh.map s)]
    [IsIso (Plus.Qh.map t)] (h : s ≫ φ' = φ ≫ F.mapHomotopyCategoryPlus.map t) :
    IsIso (derivedMap ρ φ) ↔ IsIso (derivedMap ρ φ') := by
  have h₁ : G.rightDerivedFunctorPlus.map (Plus.Qh.map s) ≫ derivedMap ρ φ' =
      derivedMap ρ φ ≫ H.rightDerivedFunctorPlus.map (Plus.Qh.map t) := by
    have h₁ := F.rightDerivedFunctorPlusUnit.naturality t
    have h₂ := (derivedCompositionMap ρ).naturality (Plus.Qh.map t)
    have h₃ : Plus.Qh.map s ≫ Plus.Qh.map φ' ≫ F.rightDerivedFunctorPlusUnit.app N' =
        (Plus.Qh.map φ ≫ F.rightDerivedFunctorPlusUnit.app N) ≫
          F.rightDerivedFunctorPlus.map (Plus.Qh.map t) := by
      rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc, Category.assoc]
      exact congrArg (Plus.Qh.map φ ≫ ·) h₁
    rw [derivedMap, derivedMap, ← Category.assoc, ← Functor.map_comp, h₃, Functor.map_comp,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) h₂
  rw [← isIso_comp_left_iff (G.rightDerivedFunctorPlus.map (Plus.Qh.map s)), h₁,
    isIso_comp_right_iff]

end Map

omit [HasDerivedCategory C] in
/-- Every map of complexes `M ⟶ F N` is quasi-isomorphic to one for complexes of injective objects,
if `F` preserves injective objects. -/
theorem exists_injective_map {F : C ⥤ D} [F.Additive] [F.PreservesInjectiveObjects]
    {M : HomotopyCategory.Plus D} {N : HomotopyCategory.Plus C}
    (φ : M ⟶ F.mapHomotopyCategoryPlus.obj N) :
    ∃ (I : HomotopyCategory.Plus (InjectiveObject D))
      (I' : HomotopyCategory.Plus (InjectiveObject C))
      (s : M ⟶ (InjectiveObject.ι D).mapHomotopyCategoryPlus.obj I)
      (t : N ⟶ (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I')
      (a : (InjectiveObject.ι D).mapHomotopyCategoryPlus.obj I ⟶ F.mapHomotopyCategoryPlus.obj
        ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I')),
      HomotopyCategory.Plus.quasiIso D s ∧ HomotopyCategory.Plus.quasiIso C t ∧
        s ≫ a = φ ≫ F.mapHomotopyCategoryPlus.map t := by
  let r : (HomotopyCategory.Plus.localizerMorphism D).RightResolution M := Classical.arbitrary _
  let r' : (HomotopyCategory.Plus.localizerMorphism C).RightResolution N := Classical.arbitrary _
  have h₁ : IsIso (Plus.Qh.map r.w) := Localization.inverts Plus.Qh _ _ r.hw
  have h₂ : CochainComplex.IsKInjective (F.mapHomotopyCategoryPlus.obj
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj r'.X₁)).1.as := by
    obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff _).1 (F.mapHomotopyCategoryPlus.obj
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj r'.X₁)).property
    have (i : ℤ) := F.injective_obj (((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj
      r'.X₁).obj.as.X i)
    exact @CochainComplex.isKInjective_of_injective _ _ _ _ n hn this
  obtain ⟨a, ha⟩ := (Plus.Qh_map_bijective_of_isKInjective
    ((InjectiveObject.ι D).mapHomotopyCategoryPlus.obj r.X₁) _ h₂).2
      (inv (Plus.Qh.map r.w) ≫ Plus.Qh.map (φ ≫ F.mapHomotopyCategoryPlus.map r'.w))
  refine ⟨r.X₁, r'.X₁, r.w, r'.w, a, r.hw, r'.hw,
    (Plus.Qh_map_bijective_of_isKInjective _ _ h₂).1 ?_⟩
  refine (Plus.Qh.map_comp _ _).trans ?_
  rw [ha, IsIso.hom_inv_id_assoc]

/-- The associativity law for transformations between compositions of right derived functors. -/
theorem derivedCompositionMap_assoc [EnoughInjectives E] {F₁ : C ⥤ D} {F₂ : D ⥤ E} {F₃ : E ⥤ E'}
    {F₁₂ : C ⥤ E} {F₂₃ : D ⥤ E'} {F : C ⥤ E'} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    [F₁₂.Additive] [F₂₃.Additive] [F.Additive] [F₁.PreservesInjectiveObjects]
    [F₂.PreservesInjectiveObjects] [F₁₂.PreservesInjectiveObjects] (e₁₂ : F₁ ⋙ F₂ ≅ F₁₂)
    (e₂₃ : F₂ ⋙ F₃ ⟶ F₂₃) (e : F₁₂ ⋙ F₃ ⟶ F) (d : F₁ ⋙ F₂₃ ⟶ F)
    (h : ∀ M, F₃.map (e₁₂.hom.app M) ≫ e.app M = e₂₃.app (F₁.obj M) ≫ d.app M) (X : Plus C) :
    F₃.rightDerivedFunctorPlus.map ((rightDerivedFunctorPlusComp e₁₂).hom.app X) ≫
        (derivedCompositionMap e).app X =
      (derivedCompositionMap e₂₃).app (F₁.rightDerivedFunctorPlus.obj X) ≫
        (derivedCompositionMap d).app X := by
  refine (isCompExtension_rightDerivedFunctorPlusComp e₁₂).assoc
    (isCompExtension_derivedCompositionMap e₂₃) (isCompExtension_derivedCompositionMap e)
    (isCompExtension_derivedCompositionMap d) (fun K ↦ ?_) (fun X ↦ ?_) X
  · apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      compositionMap_app_hom, compositionMap_app_hom, compositionMap_app_hom]
    refine ((HomotopyCategory.quotient E' (.up ℤ)).map_comp _ _).symm.trans
      (Eq.trans (congrArg _ ?_) ((HomotopyCategory.quotient E' (.up ℤ)).map_comp _ _))
    ext n
    exact h _
  · let K := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj ((injectiveQh C).objPreimage X)
    refine ⟨K, ⟨(injectiveQh C).objObjPreimageIso X⟩, ?_⟩
    have h₁ (n : ℤ) : Injective ((F₁.mapHomotopyCategoryPlus.obj K).obj.as.X n) :=
      F₁.injective_obj (K.obj.as.X n)
    have h₂ (n : ℤ) : Injective ((F₂.mapHomotopyCategoryPlus.obj
        (F₁.mapHomotopyCategoryPlus.obj K)).obj.as.X n) :=
      F₂.injective_obj ((F₁.mapHomotopyCategoryPlus.obj K).obj.as.X n)
    have : IsIso (F₁.rightDerivedFunctorPlusUnit.app K) := inferInstance
    have : IsIso (F₂.rightDerivedFunctorPlusUnit.app (F₁.mapHomotopyCategoryPlus.obj K)) :=
      inferInstance
    have : IsIso (F₃.rightDerivedFunctorPlusUnit.app (F₂.mapHomotopyCategoryPlus.obj
      (F₁.mapHomotopyCategoryPlus.obj K))) := inferInstance
    infer_instance

end ComparisonTheorems.GeometricCanonicalBasis
