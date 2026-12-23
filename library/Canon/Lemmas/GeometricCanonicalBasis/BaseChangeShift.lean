import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.DerivedTriangle

/-!
# The base change map commutes with shifts

The isomorphisms between the right derived functors of a composition and the compositions of right
derived functors commute with shifts, and so do mates. Hence the isomorphisms of derived direct
images along compositions and the base change maps commute with shifts.
-/

universe u

open CategoryTheory DerivedCategory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Mate

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [HasShift A ℤ] [HasShift A' ℤ] [HasShift B ℤ] [HasShift B' ℤ]

/-- The mate of a natural transformation that commutes with shifts commutes with shifts. -/
instance commShift_mate {L' : A ⥤ A'} {R' : A' ⥤ A} {L : B ⥤ B'} {R : B' ⥤ B} (adj' : L' ⊣ R')
    (adj : L ⊣ R) {G : A ⥤ B} {H : A' ⥤ B'} [L'.CommShift ℤ] [R'.CommShift ℤ] [L.CommShift ℤ]
    [R.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ] [adj'.CommShift ℤ] [adj.CommShift ℤ]
    (σ : R' ⋙ G ⟶ H ⋙ R) [NatTrans.CommShift σ ℤ] : NatTrans.CommShift (mate adj' adj σ) ℤ := by
  unfold mate mateEquiv
  dsimp
  infer_instance

end Mate

section Derived

attribute [local instance] commShiftRightDerivedFunctorPlus

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E]

/-- The functor on bounded below complexes up to homotopy is a restriction of the functor on all
complexes. -/
noncomputable def mapHomotopyCategoryPlusCompι (F : C ⥤ D) [F.Additive] :
    F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
      HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (.up ℤ) :=
  ObjectProperty.liftCompιIso _ _ _

instance (F : C ⥤ D) [F.Additive] : NatTrans.CommShift (mapHomotopyCategoryPlusCompι F).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (ObjectProperty.liftCompιIso _ _ _).hom ℤ)

section Comp

variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H)

instance commShift_mapHomologicalComplexCompIso :
    NatTrans.CommShift (Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom ℤ where
  shift_comm a := by
    ext K n
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f, Functor.commShiftIso_comp_hom_app,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
    exact (((congrArg (· ≫ _) ((Category.comp_id _).trans (G.map_id _))).trans
      (Category.id_comp _)).trans (Category.comp_id _).symm)

instance commShift_mapHomotopyCategoryCompIso :
    NatTrans.CommShift (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom ℤ := by
  have h : (HomotopyCategory.quotient C (.up ℤ)).whiskerLeft
      (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom =
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).hom _ ≫
            (Functor.associator _ _ _).hom ≫
            (F.mapHomologicalComplex _).whiskerLeft (G.mapHomotopyCategoryFactors (.up ℤ)).hom ≫
              (Functor.associator _ _ _).inv ≫
              Functor.whiskerRight (Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom _ ≫
                (H.mapHomotopyCategoryFactors (.up ℤ)).inv := by
    ext K
    refine Eq.symm ?_
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
    exact (congrArg (· ≫ _) ((G.mapHomotopyCategory _).map_id _)).trans ((Category.id_comp _).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
  have : NatTrans.CommShift ((HomotopyCategory.quotient C (.up ℤ)).whiskerLeft
      (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom) ℤ := by
    rw [h]
    infer_instance
  refine commShift_of_whiskerLeft (HomotopyCategory.quotient C (.up ℤ)) _ fun K ↦ ?_
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact ⟨K, 𝟙 _, inferInstance⟩

instance commShift_mapHomotopyCategoryPlusCompIso :
    NatTrans.CommShift (Functor.mapHomotopyCategoryPlusCompIso e).hom ℤ := by
  have h : Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso e).hom _ =
      (Functor.associator _ _ _).hom ≫
        F.mapHomotopyCategoryPlus.whiskerLeft (mapHomotopyCategoryPlusCompι G).hom ≫
          (Functor.associator _ _ _).inv ≫
            Functor.whiskerRight (mapHomotopyCategoryPlusCompι F).hom _ ≫
              (Functor.associator _ _ _).hom ≫ (HomotopyCategory.Plus.ι C).whiskerLeft
                (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom ≫
                  (mapHomotopyCategoryPlusCompι H).inv := by
    ext K
    refine Eq.symm ?_
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
    exact (Category.id_comp _).trans ((congrArg (· ≫ _) ((G.mapHomotopyCategory _).map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
  have : NatTrans.CommShift (Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso e).hom
      (HomotopyCategory.Plus.ι E)) ℤ := by
    rw [h]
    infer_instance
  exact commShift_of_whiskerRight (HomotopyCategory.Plus.ι E) _

end Comp

variable [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C]
  [EnoughInjectives D] (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

instance commShift_rightDerivedFunctorPlusCompUnit :
    NatTrans.CommShift (rightDerivedFunctorPlusCompUnit F G) ℤ := by
  have h : rightDerivedFunctorPlusCompUnit F G =
      Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv _ ≫
        (Functor.associator _ _ _).hom ≫
          F.mapHomotopyCategoryPlus.whiskerLeft G.rightDerivedFunctorPlusUnit ≫
            (Functor.associator _ _ _).inv ≫
              Functor.whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫
                (Functor.associator _ _ _).hom := by
    ext K
    simp [rightDerivedFunctorPlusCompUnit]
  rw [h]
  infer_instance

instance commShift_rightDerivedFunctorPlusCompIso [F.PreservesInjectiveObjects] :
    NatTrans.CommShift (rightDerivedFunctorPlusCompIso F G).hom ℤ := by
  let J := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  have hJ (X : HomotopyCategory.Plus (InjectiveObject C)) :
      IsIso ((rightDerivedFunctorPlusCompUnit F G).app (J.obj X)) := by
    have (n : ℤ) : Injective ((F.mapHomotopyCategoryPlus.obj (J.obj X)).obj.as.X n) :=
      F.injective_obj ((J.obj X).obj.as.X n)
    have h₁ : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj (J.obj X))) :=
      inferInstance
    have h₂ : IsIso (F.rightDerivedFunctorPlusUnit.app (J.obj X)) := inferInstance
    dsimp [rightDerivedFunctorPlusCompUnit]
    infer_instance
  have hJ' : IsIso (J.whiskerLeft (rightDerivedFunctorPlusCompUnit F G)) :=
    (NatTrans.isIso_iff_isIso_app _).2 hJ
  let a := asIso (J.whiskerLeft (rightDerivedFunctorPlusCompUnit F G))
  have ha : NatTrans.CommShift a.hom ℤ := inferInstanceAs
    (NatTrans.CommShift (J.whiskerLeft (rightDerivedFunctorPlusCompUnit F G)) ℤ)
  have h : (injectiveQh C).whiskerLeft (rightDerivedFunctorPlusCompIso F G).hom =
      (Functor.associator _ _ _).hom ≫ a.inv ≫
        J.whiskerLeft (F ⋙ G).rightDerivedFunctorPlusUnit ≫ (Functor.associator _ _ _).inv := by
    ext X : 2
    have hX : (rightDerivedFunctorPlusCompUnit F G).app (J.obj X) ≫
        (rightDerivedFunctorPlusCompIso F G).hom.app (Plus.Qh.obj (J.obj X)) =
          (F ⋙ G).rightDerivedFunctorPlusUnit.app (J.obj X) :=
      (Functor.rightDerivedNatTrans_app _ _ _ _ (HomotopyCategory.Plus.quasiIso C) _ _).trans
        (Category.id_comp _)
    exact ((Iso.eq_inv_comp (a.app X)).2 hX).trans
      ((Category.id_comp _).trans (congrArg (a.inv.app X ≫ ·) (Category.comp_id _))).symm
  have : NatTrans.CommShift ((injectiveQh C).whiskerLeft
      (rightDerivedFunctorPlusCompIso F G).hom) ℤ := by
    rw [h]
    infer_instance
  exact commShift_of_whiskerLeft (injectiveQh C) _ fun K ↦
    ⟨_, ((injectiveQh C).objObjPreimageIso K).inv, inferInstance⟩

omit [EnoughInjectives D] in
/-- The isomorphism of derived functors induced by an isomorphism of functors is the induced
transformation. -/
theorem rightDerivedFunctorPlusCongr_hom {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    (rightDerivedFunctorPlusCongr e).hom = rightDerivedFunctorPlusMap e.hom := by
  have : (mapHomotopyCategoryPlusCongr e).hom = mapHomotopyCategoryPlusMap e.hom := by
    ext K
    exact (HomotopyCategory.Plus.ι D).map_preimage _
  rw [rightDerivedFunctorPlusMap, ← this]
  rfl

instance {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    NatTrans.CommShift (rightDerivedFunctorPlusCongr e).hom ℤ := by
  rw [rightDerivedFunctorPlusCongr_hom]
  infer_instance

end Derived

attribute [local instance] HasDerivedCategory.standard commShiftRightDerivedFunctorPlus

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z X' Y' : Scheme.{u}}

instance (g : Z ⟶ Y) (f : Y ⟶ X) : NatTrans.CommShift (pushforwardComp ℓ g f).hom ℤ :=
  have : NatTrans.CommShift (rightDerivedFunctorPlusCompIso (AdicSheaf.pushforward ℓ g)
    (AdicSheaf.pushforward ℓ f)).hom ℤ := inferInstance
  have : NatTrans.CommShift
    (rightDerivedFunctorPlusCongr (AdicSheaf.pushforwardComp ℓ g f)).hom ℤ := inferInstance
  inferInstanceAs (NatTrans.CommShift ((rightDerivedFunctorPlusCompIso (AdicSheaf.pushforward ℓ g)
    (AdicSheaf.pushforward ℓ f)).hom ≫
      (rightDerivedFunctorPlusCongr (AdicSheaf.pushforwardComp ℓ g f)).hom) ℤ)

instance {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (w : g ≫ f = k) :
    NatTrans.CommShift (pushforwardComp' (ℓ := ℓ) w).hom ℤ := by
  subst w
  have : pushforwardComp' (ℓ := ℓ) (rfl : g ≫ f = g ≫ f) = pushforwardComp ℓ g f :=
    Iso.ext (Category.comp_id _)
  rw [this]
  infer_instance

variable {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X} (w : g' ≫ f = f' ≫ g)

instance : NatTrans.CommShift (pushforwardSquareIso (ℓ := ℓ) w).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (_ ≫ _) ℤ)

/-- The base change map commutes with shifts. -/
instance : NatTrans.CommShift (baseChange (ℓ := ℓ) w) ℤ := commShift_mate _ _ _

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
