import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Triangles of right derived functors

Let `F ⟶ G ⟶ H` be natural transformations between additive functors of abelian categories that
give short exact sequences on injective objects. Then the right derived functors form distinguished
triangles, and the third morphism of these is natural as well.

## Main definitions and results

* `rightDerivedFunctorPlusMap α`: the natural transformation of right derived functors induced by
  `α : F ⟶ G`. It commutes with shifts.
* `IsExactOnInjectives α β`: the sequences `F I ⟶ G I ⟶ H I` are short exact for injective `I`.
* `derivedConnecting`: the natural transformation from the right derived functor of `H` to the shift
  of the one of `F`.
* `derivedTriangle_distinguished`: the triangles are distinguished.
-/

open CategoryTheory DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] commShiftRightDerivedFunctorPlus

/-- A natural transformation commutes with shifts if it does so after a faithful functor. -/
theorem commShift_of_whiskerRight {A B T : Type*} [Category* A] [Category* B] [Category* T]
    [HasShift A ℤ] [HasShift B ℤ] [HasShift T ℤ] (J : B ⥤ T) [J.CommShift ℤ] [J.Faithful]
    {G H : A ⥤ B} [G.CommShift ℤ] [H.CommShift ℤ] (τ : G ⟶ H)
    [NatTrans.CommShift (Functor.whiskerRight τ J) ℤ] : NatTrans.CommShift τ ℤ where
  shift_comm a := by
    ext K
    have h := NatTrans.shift_app_comm (Functor.whiskerRight τ J) a K
    simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerRight_app, Category.assoc] at h
    apply J.map_injective
    rw [← cancel_mono ((J.commShiftIso a).hom.app _)]
    simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    rw [← h, Functor.commShiftIso_hom_naturality]

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] {F G H : C ⥤ D}
  [F.Additive] [G.Additive] [H.Additive]

section Map

instance commShift_mapHomologicalComplex (α : F ⟶ G) :
    NatTrans.CommShift (NatTrans.mapHomologicalComplex α (.up ℤ)) ℤ where
  shift_comm a := by
    ext K n
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

instance commShift_mapHomotopyCategory (α : F ⟶ G) :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory α (.up ℤ)) ℤ := by
  have h : (HomotopyCategory.quotient C (.up ℤ)).whiskerLeft
      (NatTrans.mapHomotopyCategory α (.up ℤ)) = (F.mapHomotopyCategoryFactors (.up ℤ)).hom ≫
        Functor.whiskerRight (NatTrans.mapHomologicalComplex α (.up ℤ)) _ ≫
          (G.mapHomotopyCategoryFactors (.up ℤ)).inv := by
    ext K
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have : NatTrans.CommShift ((HomotopyCategory.quotient C (.up ℤ)).whiskerLeft
      (NatTrans.mapHomotopyCategory α (.up ℤ))) ℤ := by
    rw [h]
    infer_instance
  refine commShift_of_whiskerLeft (HomotopyCategory.quotient C (.up ℤ)) _ fun K ↦ ?_
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact ⟨K, 𝟙 _, inferInstance⟩

/-- A natural transformation induces one on bounded below complexes up to homotopy. -/
noncomputable def mapHomotopyCategoryPlusMap (α : F ⟶ G) :
    F.mapHomotopyCategoryPlus ⟶ G.mapHomotopyCategoryPlus where
  app K := ObjectProperty.homMk ((NatTrans.mapHomotopyCategory α (.up ℤ)).app K.obj)
  naturality _ _ f := by
    ext : 1
    exact (NatTrans.mapHomotopyCategory α (.up ℤ)).naturality f.hom

instance commShift_mapHomotopyCategoryPlusMap (α : F ⟶ G) :
    NatTrans.CommShift (mapHomotopyCategoryPlusMap α) ℤ := by
  let e (F : C ⥤ D) [F.Additive] : F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
    HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (.up ℤ) := ObjectProperty.liftCompιIso _ _ _
  have he (F : C ⥤ D) [F.Additive] : NatTrans.CommShift (e F).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (ObjectProperty.liftCompιIso _ _ _).hom ℤ)
  have h : Functor.whiskerRight (mapHomotopyCategoryPlusMap α) (HomotopyCategory.Plus.ι D) =
      (e F).hom ≫ (HomotopyCategory.Plus.ι C).whiskerLeft
        (NatTrans.mapHomotopyCategory α (.up ℤ)) ≫ (e G).inv := by
    ext K
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have : NatTrans.CommShift (Functor.whiskerRight (mapHomotopyCategoryPlusMap α)
      (HomotopyCategory.Plus.ι D)) ℤ := by
    rw [h]
    infer_instance
  exact commShift_of_whiskerRight (HomotopyCategory.Plus.ι D) _

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- A natural transformation induces one between the right derived functors. -/
noncomputable def rightDerivedFunctorPlusMap (α : F ⟶ G) :
    F.rightDerivedFunctorPlus ⟶ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatTrans _ _ F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C)
    (Functor.whiskerRight (mapHomotopyCategoryPlusMap α) Plus.Qh)

/-- The induced natural transformation of right derived functors on complexes of injective
objects. -/
theorem rightDerivedFunctorPlusMap_app_injectiveQh (α : F ⟶ G)
    (X : HomotopyCategory.Plus (InjectiveObject C)) :
    (rightDerivedFunctorPlusMap α).app ((injectiveQh C).obj X) ≫
      ((injectiveQhCompRightDerivedIso G).app X).hom =
        ((injectiveQhCompRightDerivedIso F).app X).hom ≫
          Plus.Qh.map ((mapHomotopyCategoryPlusMap α).app
            ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact Functor.rightDerivedNatTrans_app F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso C)
    (Functor.whiskerRight (mapHomotopyCategoryPlusMap α) Plus.Qh)
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)

instance commShift_rightDerivedFunctorPlusMap (α : F ⟶ G) :
    NatTrans.CommShift (rightDerivedFunctorPlusMap α) ℤ := by
  have h : (injectiveQh C).whiskerLeft (rightDerivedFunctorPlusMap α) =
      (injectiveQhCompRightDerivedIso F).hom ≫
        (InjectiveObject.ι C).mapHomotopyCategoryPlus.whiskerLeft
          (Functor.whiskerRight (mapHomotopyCategoryPlusMap α) Plus.Qh) ≫
            (injectiveQhCompRightDerivedIso G).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    ext X : 2
    exact rightDerivedFunctorPlusMap_app_injectiveQh α X
  have : NatTrans.CommShift ((injectiveQh C).whiskerLeft (rightDerivedFunctorPlusMap α)) ℤ := by
    rw [h]
    infer_instance
  exact commShift_of_whiskerLeft (injectiveQh C) _ fun K ↦
    ⟨_, ((injectiveQh C).objObjPreimageIso K).inv, inferInstance⟩

end Map

/-- The natural transformations `α : F ⟶ G` and `β : G ⟶ H` give short exact sequences on injective
objects. -/
structure IsExactOnInjectives (α : F ⟶ G) (β : G ⟶ H) : Prop where
  comp_eq_zero : α ≫ β = 0
  shortExact (I : C) [Injective I] : (ShortComplex.mk (α.app I) (β.app I)
    (by rw [← NatTrans.comp_app, comp_eq_zero]; rfl)).ShortExact

variable {α : F ⟶ G} {β : G ⟶ H} (h : IsExactOnInjectives α β)

section Complexes

/-- The complex in `C` of a bounded below complex of injective objects up to homotopy. -/
noncomputable abbrev injectiveComplex (X : HomotopyCategory.Plus (InjectiveObject C)) :
    CochainComplex C ℤ :=
  ((InjectiveObject.ι C).mapHomologicalComplex _).obj X.obj.as

/-- The sequence of complexes `F K ⟶ G K ⟶ H K`. -/
noncomputable abbrev mapShortComplex (K : CochainComplex C ℤ) : ShortComplex (CochainComplex D ℤ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex β (.up ℤ)).app K) (by
      ext n
      exact congrArg (fun γ ↦ γ.app (K.X n)) h.comp_eq_zero)

/-- The sequence `F K ⟶ G K ⟶ H K` is natural in the complex `K`. -/
noncomputable def mapShortComplexMap {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    mapShortComplex h K ⟶ mapShortComplex h L where
  τ₁ := (F.mapHomologicalComplex (.up ℤ)).map f
  τ₂ := (G.mapHomologicalComplex (.up ℤ)).map f
  τ₃ := (H.mapHomologicalComplex (.up ℤ)).map f
  comm₁₂ := (NatTrans.mapHomologicalComplex α (.up ℤ)).naturality f
  comm₂₃ := (NatTrans.mapHomologicalComplex β (.up ℤ)).naturality f

theorem shortExact_mapShortComplex (X : HomotopyCategory.Plus (InjectiveObject C)) :
    (mapShortComplex h (injectiveComplex X)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have : Injective ((injectiveComplex X).X n) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj (X.obj.as.X n)))
  exact h.shortExact ((injectiveComplex X).X n)

variable [HasDerivedCategory D]

variable (F) in
/-- The two ways to view the complex `F X` as an object of the derived category. -/
noncomputable def QhInjectiveIso (X : HomotopyCategory.Plus (InjectiveObject C)) :
    Plus.ι.obj (((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙
      Plus.Qh).obj X) ≅ Q.obj ((F.mapHomologicalComplex _).obj (injectiveComplex X)) :=
  (quotientCompQhIso D).app _

variable (F) in
theorem map_comp_QhInjectiveIso_hom {X Y : HomotopyCategory.Plus (InjectiveObject C)} {f : X ⟶ Y}
    {f' : X.obj.as ⟶ Y.obj.as} (hf : (HomotopyCategory.quotient _ _).map f' = f.hom) :
    Plus.ι.map (((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙
      Plus.Qh).map f) ≫ (QhInjectiveIso F Y).hom = (QhInjectiveIso F X).hom ≫
        Q.map ((F.mapHomologicalComplex _).map
          (((InjectiveObject.ι C).mapHomologicalComplex _).map f')) := by
  obtain ⟨f⟩ := f
  subst hf
  exact quotientCompQhIso_hom_naturality _

private theorem comp_eq_comp_of_squares {T : Type*} [Category* T] {a a' b b' c c' d d' e e' : T}
    {m₁ : a ⟶ a'} {q : a ⟶ b} {q' : a' ⟶ b'} {m₂ : b ⟶ b'} {δ : b ⟶ c} {δ' : b' ⟶ c'} {m₃ : c ⟶ c'}
    {r : c ⟶ d} {r' : c' ⟶ d'} {m₄ : d ⟶ d'} {s : d ⟶ e} {s' : d' ⟶ e'} {m₅ : e ⟶ e'}
    (h₁ : m₁ ≫ q' = q ≫ m₂) (h₂ : δ ≫ m₃ = m₂ ≫ δ') (h₃ : r ≫ m₄ = m₃ ≫ r')
    (h₄ : m₄ ≫ s' = s ≫ m₅) : m₁ ≫ q' ≫ δ' ≫ r' ≫ s' = (q ≫ δ ≫ r ≫ s) ≫ m₅ := by
  simp only [Category.assoc, ← h₄, reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% h₃]

/-- The connecting morphism of the sequences `F X ⟶ G X ⟶ H X` for complexes `X` of injective
objects. -/
noncomputable def injectiveConnecting :
    (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ H.mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙ Plus.Qh) ⋙
        shiftFunctor (Plus D) (1 : ℤ) where
  app X := Plus.ι.preimage ((QhInjectiveIso H X).hom ≫
    triangleOfSESδ (shortExact_mapShortComplex h X) ≫
      (shiftFunctor (DerivedCategory D) (1 : ℤ)).map (QhInjectiveIso F X).inv ≫
        (Plus.ι.commShiftIso (1 : ℤ)).inv.app _)
  naturality X Y f := by
    obtain ⟨f', hf⟩ := (HomotopyCategory.quotient _ _).map_surjective f.hom
    apply Plus.ι.map_injective
    have h₁ := map_comp_QhInjectiveIso_hom F hf
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h₁
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    exact comp_eq_comp_of_squares (map_comp_QhInjectiveIso_hom H hf)
      (triangleOfSESδ_naturality _ _
        (mapShortComplexMap h (((InjectiveObject.ι C).mapHomologicalComplex _).map f')))
      (((shiftFunctor _ (1 : ℤ)).map_comp _ _).symm.trans
        ((congrArg (shiftFunctor _ (1 : ℤ)).map h₁).trans ((shiftFunctor _ (1 : ℤ)).map_comp _ _)))
      ((Plus.ι.commShiftIso (1 : ℤ)).inv.naturality _)

end Complexes

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

variable (F) in
/-- The right derived functor extends the functor on complexes of injective objects. -/
@[implicit_reducible]
noncomputable def injectiveQhLifting : Localization.Lifting (injectiveQh C)
    (MorphismProperty.isomorphisms _) ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙
      F.mapHomotopyCategoryPlus ⋙ Plus.Qh) F.rightDerivedFunctorPlus :=
  ⟨injectiveQhCompRightDerivedIso F⟩

attribute [local instance] injectiveQhLifting in
/-- The connecting morphism from the right derived functor of `H` to the shift of the one of `F`, if
`F ⟶ G ⟶ H` is exact on injective objects. -/
noncomputable def derivedConnecting : H.rightDerivedFunctorPlus ⟶
    F.rightDerivedFunctorPlus ⋙ shiftFunctor (Plus D) (1 : ℤ) :=
  Localization.liftNatTrans (injectiveQh C) (MorphismProperty.isomorphisms _) _ _ _ _
    (injectiveConnecting h)

variable (F) in
/-- The right derived functor on a complex of injective objects. -/
noncomputable def derivedInjectiveIso (X : HomotopyCategory.Plus (InjectiveObject C)) :
    Plus.ι.obj (F.rightDerivedFunctorPlus.obj ((injectiveQh C).obj X)) ≅
      Q.obj ((F.mapHomologicalComplex _).obj (injectiveComplex X)) :=
  Plus.ι.mapIso ((injectiveQhCompRightDerivedIso F).app X) ≪≫ QhInjectiveIso F X

theorem map_comp_derivedInjectiveIso_hom (α : F ⟶ G)
    (X : HomotopyCategory.Plus (InjectiveObject C)) :
    Plus.ι.map ((rightDerivedFunctorPlusMap α).app ((injectiveQh C).obj X)) ≫
      (derivedInjectiveIso G X).hom = (derivedInjectiveIso F X).hom ≫
        Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app (injectiveComplex X)) := by
  have h := congrArg Plus.ι.map (rightDerivedFunctorPlusMap_app_injectiveQh α X)
  rw [Functor.map_comp, Functor.map_comp] at h
  rw [derivedInjectiveIso, derivedInjectiveIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, ← Category.assoc, h, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (quotientCompQhIso_hom_naturality _)

private theorem comp_eq_comp_of_inverses {T : Type*} [Category* T] {a b c d e f g i : T} {p : a ⟶ b}
    {q : b ⟶ c} {δ : c ⟶ d} {r : d ⟶ e} {s : e ⟶ f} {t : f ⟶ g} {s' : g ⟶ i} {u : i ⟶ d}
    {v : e ⟶ i} (h₁ : s ≫ t ≫ s' = v) (h₂ : r ≫ v ≫ u = 𝟙 d) :
    ((p ≫ (q ≫ δ ≫ r ≫ s) ≫ t) ≫ s') ≫ u = (p ≫ q) ≫ δ := by
  simp only [Category.assoc, reassoc_of% h₁, h₂, Category.comp_id]

attribute [local instance] injectiveQhLifting in
theorem derivedConnecting_comp_derivedInjectiveIso_hom
    (X : HomotopyCategory.Plus (InjectiveObject C)) :
    (Plus.ι.map ((derivedConnecting h).app ((injectiveQh C).obj X)) ≫
      (Plus.ι.commShiftIso (1 : ℤ)).hom.app _) ≫
        (shiftFunctor (DerivedCategory D) (1 : ℤ)).map (derivedInjectiveIso F X).hom =
      (derivedInjectiveIso H X).hom ≫ triangleOfSESδ (shortExact_mapShortComplex h X) := by
  have h₁ : (derivedConnecting h).app ((injectiveQh C).obj X) =
      (injectiveQhCompRightDerivedIso H).hom.app X ≫ (injectiveConnecting h).app X ≫
        ((injectiveQhCompRightDerivedIso F).inv.app X)⟦(1 : ℤ)⟧' :=
    Localization.liftNatTrans_app (injectiveQh C) (MorphismProperty.isomorphisms _) _ _
      H.rightDerivedFunctorPlus (F.rightDerivedFunctorPlus ⋙ shiftFunctor (Plus D) (1 : ℤ))
      (injectiveConnecting h) X
  have h₂ : Plus.ι.map ((injectiveConnecting h).app X) = _ := Functor.map_preimage _ _
  have h₃ := (Plus.ι.commShiftIso (1 : ℤ)).hom.naturality
    ((injectiveQhCompRightDerivedIso F).inv.app X)
  rw [h₁, Functor.map_comp, Functor.map_comp, h₂]
  refine comp_eq_comp_of_inverses (v := (shiftFunctor _ (1 : ℤ)).map (Plus.ι.map
    ((injectiveQhCompRightDerivedIso F).inv.app X))) ?_ ?_
  · exact (congrArg (_ ≫ ·) h₃).trans (Iso.inv_hom_id_app_assoc _ _ _)
  · refine ((shiftFunctor _ (1 : ℤ)).map_comp_assoc _ _ _).symm.trans
      (((shiftFunctor _ (1 : ℤ)).map_comp _ _).symm.trans ?_)
    exact (congrArg (shiftFunctor _ (1 : ℤ)).map (derivedInjectiveIso F X).inv_hom_id).trans
      ((shiftFunctor _ (1 : ℤ)).map_id _)

/-- If `F ⟶ G ⟶ H` is exact on injective objects, the right derived functors form distinguished
triangles. -/
theorem derivedTriangle_distinguished (K : Plus C) :
    Triangle.mk ((rightDerivedFunctorPlusMap α).app K) ((rightDerivedFunctorPlusMap β).app K)
      ((derivedConnecting h).app K) ∈ distTriang (Plus D) := by
  let X := (injectiveQh C).objPreimage K
  let e := (injectiveQh C).objObjPreimageIso K
  refine isomorphic_distinguished _ ?_ _ (Triangle.isoMk _
    (Triangle.mk ((rightDerivedFunctorPlusMap α).app ((injectiveQh C).obj X))
      ((rightDerivedFunctorPlusMap β).app ((injectiveQh C).obj X))
      ((derivedConnecting h).app ((injectiveQh C).obj X)))
    (F.rightDerivedFunctorPlus.mapIso e.symm) (G.rightDerivedFunctorPlus.mapIso e.symm)
    (H.rightDerivedFunctorPlus.mapIso e.symm)
    ((rightDerivedFunctorPlusMap α).naturality e.inv).symm
    ((rightDerivedFunctorPlusMap β).naturality e.inv).symm
    ((derivedConnecting h).naturality e.inv).symm)
  exact isomorphic_distinguished _ (triangleOfSES_distinguished (shortExact_mapShortComplex h X)) _
    (Triangle.isoMk _ _ (derivedInjectiveIso F X) (derivedInjectiveIso G X)
      (derivedInjectiveIso H X) (map_comp_derivedInjectiveIso_hom α X)
      (map_comp_derivedInjectiveIso_hom β X) (derivedConnecting_comp_derivedInjectiveIso_hom h X))

end ComparisonTheorems.GeometricCanonicalBasis
