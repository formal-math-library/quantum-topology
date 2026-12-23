import Canon.Lemmas.ClassicalLanglands.RightDerivedComposition
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedComp
import Canon.Lemmas.MicrolocalSheaf.Derived.Model

/-!
# Right derived functors in degree zero

For an additive functor `F` there is a morphism `F.toRightDerivedPlusSingle` from `F M`, as a
complex in degree zero, to the right derived functor of `F` at `M`.

## Main results

* `toRightDerivedPlusSingle_app_comp`, `toRightDerivedPlusSingle_app_congr` and
  `toRightDerivedPlusSingle_app_id`: this morphism for compositions, isomorphisms and the identity.
* `derivedPlus_homEquiv_symm_toRightDerivedPlusSingle`: for an adjunction `G ⊣ F` such that `G` is
  exact, the adjoint of `M ⟶ F N ⟶ R F N` is the adjoint `G M ⟶ N`.
-/

open CategoryTheory Limits DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

omit [HasDerivedCategory C] [HasDerivedCategory D] in
/-- The isomorphism `F M[0] ≅ F (M[0])` in the homotopy category comes from the one of complexes. -/
theorem mapHomotopyCategoryPlusSingleFunctorIso_inv_app_hom (F : C ⥤ D) [F.Additive] (M : C) :
    (F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M).hom = (HomotopyCategory.quotient D _).map
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app M) :=
  Category.comp_id _

omit [HasDerivedCategory C] [HasDerivedCategory D] in
/-- The isomorphism `F (M[0]) ≅ F M[0]` in the homotopy category comes from the one of complexes. -/
theorem mapHomotopyCategoryPlusSingleFunctorIso_hom_app_hom (F : C ⥤ D) [F.Additive] (M : C) :
    (F.mapHomotopyCategoryPlusSingleFunctorIso.hom.app M).hom = (HomotopyCategory.quotient D _).map
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app M) :=
  Category.id_comp _

section Comp

variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive]
  [F.PreservesInjectiveObjects] [EnoughInjectives C] [EnoughInjectives D]

/-- The morphisms to right derived functors for a composition of functors. -/
theorem toRightDerivedPlusSingle_app_comp (e : F ⋙ G ≅ H) (M : C) :
    G.toRightDerivedPlusSingle.app (F.obj M) ≫
      G.rightDerivedFunctorPlus.map (F.toRightDerivedPlusSingle.app M) ≫
        (rightDerivedFunctorPlusComp e).hom.app ((Plus.singleFunctor C 0).obj M) =
      (Plus.singleFunctor E 0).map (e.hom.app M) ≫ H.toRightDerivedPlusSingle.app M := by
  let K := (HomotopyCategory.Plus.singleFunctor C 0).obj M
  have h₁ := isCompExtension_rightDerivedFunctorPlusComp e K
  have h₂ := Functor.mapHomotopyCategoryPlusSingleFunctorIso_comp e M
  have h₃ : G.mapHomotopyCategoryPlusSingleFunctorIso.inv.app (F.obj M) ≫
      G.mapHomotopyCategoryPlus.map (F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M) ≫
        (Functor.mapHomotopyCategoryPlusCompIso e).hom.app K =
      (HomotopyCategory.Plus.singleFunctor E 0).map (e.hom.app M) ≫
        H.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M := by
    rw [← cancel_epi ((HomotopyCategory.Plus.singleFunctor E 0).map (e.inv.app M)),
      ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← cancel_mono ((Functor.mapHomotopyCategoryPlusCompIso e).inv.app K)]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    exact (congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)).trans h₂.symm
  have h₄ := G.rightDerivedFunctorPlusUnit.naturality
    (F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M)
  have h₅ := congrArg Plus.Qh.map h₃
  simp only [Functor.map_comp] at h₅
  change (Plus.Qh.map (G.mapHomotopyCategoryPlusSingleFunctorIso.inv.app (F.obj M)) ≫
      G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.singleFunctor D 0).obj (F.obj M))) ≫
    G.rightDerivedFunctorPlus.map
      (Plus.Qh.map (F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M) ≫
        F.rightDerivedFunctorPlusUnit.app K) ≫
          (rightDerivedFunctorPlusComp e).hom.app (Plus.Qh.obj K) =
    Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor E 0).map (e.hom.app M)) ≫
      Plus.Qh.map (H.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M) ≫
        H.rightDerivedFunctorPlusUnit.app K
  rw [← reassoc_of% h₅, ← h₁, Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) ((reassoc_of% h₄) _).symm

end Comp

section Iso

variable [EnoughInjectives C]

/-- The morphisms to the right derived functors of isomorphic functors. -/
theorem toRightDerivedPlusSingle_app_congr {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)
    (M : C) :
    F.toRightDerivedPlusSingle.app M ≫
        (rightDerivedFunctorPlusCongr e).hom.app ((Plus.singleFunctor C 0).obj M) =
      (Plus.singleFunctor D 0).map (e.hom.app M) ≫ G.toRightDerivedPlusSingle.app M := by
  let K := (HomotopyCategory.Plus.singleFunctor C 0).obj M
  have h₁ : F.rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedFunctorPlusCongr e).hom.app (Plus.Qh.obj K) =
        Plus.Qh.map ((mapHomotopyCategoryPlusCongr e).hom.app K) ≫
          G.rightDerivedFunctorPlusUnit.app K :=
    Functor.rightDerivedNatTrans_app _ _ _ _ (HomotopyCategory.Plus.quasiIso C) _ K
  have h₂ : F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M ≫
      (mapHomotopyCategoryPlusCongr e).hom.app K =
      (HomotopyCategory.Plus.singleFunctor D 0).map (e.hom.app M) ≫
        G.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M := by
    have h : ((mapHomotopyCategoryPlusCongr e).hom.app K).hom = (HomotopyCategory.quotient D _).map
        ((NatTrans.mapHomologicalComplex e.hom _).app K.obj.as) :=
      (HomotopyCategory.Plus.ι D).map_preimage _
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, h,
      mapHomotopyCategoryPlusSingleFunctorIso_inv_app_hom,
      mapHomotopyCategoryPlusSingleFunctorIso_inv_app_hom]
    have h' : (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app M ≫
        (NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app
          ((HomologicalComplex.single C (.up ℤ) 0).obj M) =
        (HomologicalComplex.single D (.up ℤ) 0).map (e.hom.app M) ≫
          (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app M := by
      apply HomologicalComplex.from_single_hom_ext
      simp [HomologicalComplex.single_map_f_self,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
      erw [Category.assoc, e.hom.naturality, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    exact ((HomotopyCategory.quotient D (.up ℤ)).map_comp _ _).symm.trans
      ((congrArg _ h').trans ((HomotopyCategory.quotient D (.up ℤ)).map_comp _ _))
  have h₃ := congrArg Plus.Qh.map h₂
  simp only [Functor.map_comp] at h₃
  change (Plus.Qh.map (F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M) ≫
      F.rightDerivedFunctorPlusUnit.app K) ≫
        (rightDerivedFunctorPlusCongr e).hom.app (Plus.Qh.obj K) =
    Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor D 0).map (e.hom.app M)) ≫
      Plus.Qh.map (G.mapHomotopyCategoryPlusSingleFunctorIso.inv.app M) ≫
        G.rightDerivedFunctorPlusUnit.app K
  rw [← reassoc_of% h₃, ← h₁, Category.assoc]

/-- The morphism to the right derived functor of the identity. -/
theorem toRightDerivedPlusSingle_app_id (M : C) :
    (𝟭 C).toRightDerivedPlusSingle.app M ≫
      (rightDerivedFunctorPlusId C).hom.app ((Plus.singleFunctor C 0).obj M) = 𝟙 _ := by
  let K := (HomotopyCategory.Plus.singleFunctor C 0).obj M
  let i : (𝟭 C).mapHomotopyCategoryPlus.obj K ⟶ K := (HomotopyCategory.Plus.ι C).preimage (𝟙 K.obj)
  have h₁ : (𝟭 C).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedFunctorPlusId C).hom.app (Plus.Qh.obj K) = Plus.Qh.map i := by
    refine (Functor.rightDerivedNatTrans_app _ _ _ _ (HomotopyCategory.Plus.quasiIso C) _ K).trans
      ((Category.id_comp _).trans ?_)
    rfl
  have h₂ : (𝟭 C).mapHomotopyCategoryPlusSingleFunctorIso.inv.app M ≫ i = 𝟙 K := by
    have h : i.hom = 𝟙 K.obj := (HomotopyCategory.Plus.ι C).map_preimage _
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, h,
      mapHomotopyCategoryPlusSingleFunctorIso_inv_app_hom]
    have h' : (HomologicalComplex.singleMapHomologicalComplex (𝟭 C) (.up ℤ) 0).inv.app M =
        𝟙 ((HomologicalComplex.single C (.up ℤ) 0).obj M) := by
      apply HomologicalComplex.from_single_hom_ext
      rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
      exact Iso.hom_inv_id _
    exact (Category.comp_id _).trans ((congrArg _ h').trans
      ((HomotopyCategory.quotient C (.up ℤ)).map_id _))
  change (Plus.Qh.map ((𝟭 C).mapHomotopyCategoryPlusSingleFunctorIso.inv.app M) ≫
    (𝟭 C).rightDerivedFunctorPlusUnit.app K) ≫
      (rightDerivedFunctorPlusId C).hom.app (Plus.Qh.obj K) = 𝟙 (Plus.Qh.obj K)
  rw [Category.assoc, h₁, ← Functor.map_comp, h₂]
  exact Plus.Qh.map_id K

end Iso

section Adjunction

variable [EnoughInjectives D] {G : C ⥤ D} {F : D ⥤ C} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [F.Additive] (adj : G ⊣ F)

/-- The counit of the derived adjunction extends the one of complexes. -/
theorem map_rightDerivedFunctorPlusUnit_comp_derivedPlusCounit (K : HomotopyCategory.Plus D) :
    G.mapDerivedPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        adj.derivedPlusCounit.app (Plus.Qh.obj K) =
      G.mapDerivedPlusFactors.hom.app _ ≫ Plus.Qh.map (adj.mapHomotopyPlus.counit.app K) := by
  let r : (HomotopyCategory.Plus.localizerMorphism D).RightResolution K := Classical.arbitrary _
  let I := (InjectiveObject.ι D).mapHomotopyCategoryPlus.obj r.X₁
  let w : K ⟶ I := r.w
  have hw : IsIso (Plus.Qh.map w) := Localization.inverts Plus.Qh _ _ r.hw
  have h₁ := adj.map_rightDerivedUnit_comp_derivedPlusCounit (K := I) fun n ↦ (r.X₁.obj.as.X n).2
  have h₂ := adj.derivedPlusCounit.naturality (Plus.Qh.map w)
  have h₃ := F.rightDerivedFunctorPlusUnit.naturality w
  have h₄ := G.mapDerivedPlusFactors.hom.naturality (F.mapHomotopyCategoryPlus.map w)
  have h₅ := congrArg Plus.Qh.map (adj.mapHomotopyPlus.counit.naturality w)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h₁ h₂ h₃ h₄ h₅
  rw [Functor.map_comp, Functor.map_comp] at h₅
  rw [← cancel_mono (Plus.Qh.map w), Category.assoc, Category.assoc, ← h₂, ← h₅,
    ← Functor.map_comp_assoc, ← h₃, Functor.map_comp_assoc, h₁, reassoc_of% h₄]

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives D] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] in
/-- The adjoint of a morphism of complexes in degree zero is the adjoint morphism in degree zero. -/
theorem map_comp_mapHomotopyPlus_counit_app {M : C} {N : D} (u : M ⟶ F.obj N) :
    G.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.singleFunctor C 0).map u ≫
        F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app N) ≫
        adj.mapHomotopyPlus.counit.app ((HomotopyCategory.Plus.singleFunctor D 0).obj N) =
      G.mapHomotopyCategoryPlusSingleFunctorIso.hom.app M ≫
        (HomotopyCategory.Plus.singleFunctor D 0).map ((adj.homEquiv M N).symm u) := by
  have h : (G.mapHomologicalComplex (.up ℤ)).map ((HomologicalComplex.single C (.up ℤ) 0).map u ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app N) ≫
        adj.mapComplexes.counit.app ((HomologicalComplex.single D (.up ℤ) 0).obj N) =
      (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.app M ≫
        (HomologicalComplex.single D (.up ℤ) 0).map ((adj.homEquiv M N).symm u) := by
    rw [← cancel_epi ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app M),
      Iso.inv_hom_id_app_assoc]
    apply HomologicalComplex.from_single_hom_ext
    simp [HomologicalComplex.single_map_f_self,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self, Adjunction.mapComplexes]
    have aux {A B : D} {M' P : C} (a : A ⟶ G.obj M) (b : M' ≅ M) (c : P ≅ F.obj N) (d : B ≅ N) :
        (a ≫ G.map b.inv) ≫ (G.map b.hom ≫ G.map u ≫ G.map c.inv) ≫
          G.map (c.hom ≫ F.map d.inv) ≫ adj.counit.app B =
        a ≫ (adj.homEquiv M N).symm u ≫ d.inv := by
      simp only [Adjunction.homEquiv_counit, Category.assoc, Functor.map_comp,
        Iso.map_inv_hom_id_assoc]
      exact congrArg (_ ≫ _ ≫ ·) (adj.counit.naturality d.inv)
    exact aux _ _ _ _
  have h' : ((HomotopyCategory.Plus.singleFunctor C 0).map u ≫
      F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app N).hom = (HomotopyCategory.quotient C _).map
        ((HomologicalComplex.single C (.up ℤ) 0).map u ≫
          (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app N) :=
    (congrArg (_ ≫ ·) (mapHomotopyCategoryPlusSingleFunctorIso_inv_app_hom F N)).trans
      ((HomotopyCategory.quotient C (.up ℤ)).map_comp _ _).symm
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    mapHomotopyCategoryPlusSingleFunctorIso_hom_app_hom]
  refine Eq.trans ?_ ((congrArg (HomotopyCategory.quotient D (.up ℤ)).map h).trans
    ((HomotopyCategory.quotient D (.up ℤ)).map_comp _ _))
  exact (congrArg (· ≫ _) (congrArg (G.mapHomotopyCategory (.up ℤ)).map h')).trans
    ((HomotopyCategory.quotient D (.up ℤ)).map_comp _ _).symm

/-- The adjoint of `M ⟶ F N ⟶ R F N` is the adjoint `G M ⟶ N`. -/
theorem derivedPlus_homEquiv_symm_toRightDerivedPlusSingle {M : C} {N : D} (u : M ⟶ F.obj N) :
    (adj.derivedPlus.homEquiv _ _).symm
        ((Plus.singleFunctor C 0).map u ≫ F.toRightDerivedPlusSingle.app N) =
      G.mapDerivedPlusFactors.hom.app _ ≫
        Plus.Qh.map (G.mapHomotopyCategoryPlusSingleFunctorIso.hom.app M) ≫
          (Plus.singleFunctor D 0).map ((adj.homEquiv M N).symm u) := by
  let g := (HomotopyCategory.Plus.singleFunctor C 0).map u ≫
    F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app N
  have h₁ : (Plus.singleFunctor C 0).map u ≫ F.toRightDerivedPlusSingle.app N =
      Plus.Qh.map g ≫ F.rightDerivedFunctorPlusUnit.app _ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Plus.Qh.map_comp
      ((HomotopyCategory.Plus.singleFunctor C 0).map u)
        (F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app N)).symm)
  have h₂ := (Plus.Qh.map_comp _ _).symm.trans ((congrArg Plus.Qh.map
    (map_comp_mapHomotopyPlus_counit_app adj u)).trans (Plus.Qh.map_comp _ _))
  rw [h₁, Adjunction.derivedPlus, Adjunction.mkOfHomEquiv_homEquiv]
  change G.mapDerivedPlus.map (Plus.Qh.map g ≫ F.rightDerivedFunctorPlusUnit.app _) ≫
    adj.derivedPlusCounit.app (Plus.Qh.obj _) = _
  rw [Functor.map_comp, Category.assoc, map_rightDerivedFunctorPlusUnit_comp_derivedPlusCounit]
  exact (G.mapDerivedPlusFactors.hom.naturality_assoc g _).trans (congrArg (_ ≫ ·) h₂)

end Adjunction

section Exact

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The functor on derived categories that an exact functor `G` induces is on complexes in degree
zero the one of complexes. -/
theorem mapDerivedPlusSingleIso_hom_app (M : C) : (mapDerivedPlusSingleIso G 0).hom.app M =
    G.mapDerivedPlusFactors.hom.app _ ≫
      Plus.Qh.map (G.mapHomotopyCategoryPlusSingleFunctorIso.hom.app M) := by
  let K := (CochainComplex.singleFunctor C 0).obj M
  have h₁ : Plus.ι.map ((mapDerivedPlusSingleIso G 0).hom.app M) =
      (G.mapDerivedCategorySingleFunctor 0).hom.app M :=
    Plus.ι.map_preimage _
  have h₃ : G.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj K) =
      G.mapDerivedCategoryFactors.hom.app K := by
    refine (G.mapDerivedCategoryFactorsh_hom_app K).trans ?_
    refine (congrArg (· ≫ _) (G.mapDerivedCategory.map_id _)).trans ((Category.id_comp _).trans ?_)
    exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans (DerivedCategory.Qh.map_id _))).trans
      (Category.comp_id _)
  have h₄ : Plus.ι.map (G.mapDerivedPlusFactors.hom.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj M)) = G.mapDerivedCategoryFactors.hom.app K :=
    h₃
  have h₅ : (G.mapDerivedCategorySingleFunctor 0).hom.app M =
      G.mapDerivedCategoryFactors.hom.app K ≫
        Q.map ((G.mapCochainComplexSingleFunctor 0).hom.app M) :=
    (Iso.inv_comp_eq (G.mapDerivedCategoryFactors.app K)).1
      (G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app M)
  apply Plus.ι.map_injective
  refine h₁.trans (Eq.trans ?_ (Plus.ι.map_comp _ _).symm)
  refine h₅.trans (congrArg₂ (· ≫ ·) h₄.symm ?_)
  exact congrArg Qh.map (mapHomotopyCategoryPlusSingleFunctorIso_hom_app_hom G M).symm

end Exact

end ComparisonTheorems.GeometricCanonicalBasis
