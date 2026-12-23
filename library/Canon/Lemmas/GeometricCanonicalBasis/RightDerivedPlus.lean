import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Right derived functors on bounded below derived categories

Let `F` be an additive functor between abelian categories, the first with enough injective objects.
Mathlib defines its right derived functor `F.rightDerivedFunctorPlus`.

## Main results

* `isTriangulated_rightDerivedFunctorPlus`: the right derived functor is triangulated. It commutes
  with shifts by `commShiftRightDerivedFunctorPlus`, and so does its unit.
* `isGE_rightDerivedFunctorPlus_obj`: the right derived functor keeps complexes without cohomology
  in degrees less than `n`.
* `rightDerivedFunctorPlusCompIso`: the right derived functor of a composition is the composition of
  the right derived functors if the first functor preserves injective objects.
* `rightDerivedFunctorPlusHomologyIso`, `rightDerivedFunctorPlusSingleIso`: the right derived
  functor of an exact functor commutes with cohomology and extends the functor.
-/

open CategoryTheory Limits DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

/-- The image of a map of complexes in the derived category is an isomorphism if and only if the map
is a quasi-isomorphism. -/
theorem isIso_Qh_map_iff_quasiIso {K L : HomotopyCategory.Plus C} {f : K ⟶ L}
    {g : K.obj.as ⟶ L.obj.as} (h : f.hom = (HomotopyCategory.quotient C (.up ℤ)).map g) :
    IsIso (Plus.Qh.map f) ↔ QuasiIso g := by
  rw [← isIso_Q_map_iff_quasiIso]
  have h₁ : Plus.ι.map (Plus.Qh.map f) = Q.map g := congrArg Qh.map h
  rw [← h₁]
  exact (isIso_iff_of_reflects_iso _ Plus.ι).symm

section Injective

variable (C) in
/-- The functor from bounded below complexes of injective objects to the derived category. -/
noncomputable abbrev injectiveQh : HomotopyCategory.Plus (InjectiveObject C) ⥤ Plus C :=
  (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ Plus.Qh

/-- Morphisms between complexes of injective objects are the same up to homotopy and in the derived
category. -/
theorem map_injectiveQh_bijective (K L : HomotopyCategory.Plus (InjectiveObject C)) :
    Function.Bijective ((injectiveQh C).map : (K ⟶ L) → _) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective L
  exact (Plus.Qh_map_bijective_of_isKInjective _ _ (inferInstanceAs (CochainComplex.IsKInjective
    (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj)))).comp
      ⟨(InjectiveObject.ι C).mapHomotopyCategoryPlus.map_injective,
        (InjectiveObject.ι C).mapHomotopyCategoryPlus.map_surjective⟩

instance : (injectiveQh C).Full := ⟨(map_injectiveQh_bijective _ _).2⟩

instance : (injectiveQh C).Faithful := ⟨fun h ↦ (map_injectiveQh_bijective _ _).1 h⟩

instance [EnoughInjectives C] : (injectiveQh C).IsEquivalence where

instance [EnoughInjectives C] : (injectiveQh C).IsLocalization (MorphismProperty.isomorphisms _) :=
  .of_isEquivalence _ _ le_rfl

end Injective

section Triangulated

/-- A natural transformation commutes with shifts if it does so on objects `J.obj X` for a functor
`J`, and every object has a morphism to an object `J.obj X` that the target maps to an
isomorphism. -/
theorem commShift_of_whiskerLeft {A B T : Type*} [Category* A] [Category* B] [Category* T]
    [HasShift A ℤ] [HasShift B ℤ] [HasShift T ℤ] (J : A ⥤ B) [J.CommShift ℤ] {G H : B ⥤ T}
    [G.CommShift ℤ] [H.CommShift ℤ] (τ : G ⟶ H) [NatTrans.CommShift (J.whiskerLeft τ) ℤ]
    (h : ∀ K : B, ∃ (X : A) (w : K ⟶ J.obj X), IsIso (H.map w)) : NatTrans.CommShift τ ℤ where
  shift_comm a := by
    ext K
    obtain ⟨X, w, hw⟩ := h K
    have h₁ := NatTrans.shift_app_comm (J.whiskerLeft τ) a X
    simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc] at h₁
    have h₂ := (cancel_epi _).1 (h₁.trans (NatTrans.naturality_assoc τ _ _).symm)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [← cancel_mono ((shiftFunctor T a).map (H.map w)), Category.assoc, Category.assoc,
      ← Functor.map_comp, ← τ.naturality w, Functor.map_comp, ← H.commShiftIso_hom_naturality w a,
      ← NatTrans.naturality_assoc, ← h₂, ← G.commShiftIso_hom_naturality_assoc w a]

variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- The right derived functor on complexes of injective objects. -/
noncomputable def injectiveQhCompRightDerivedIso :
    injectiveQh C ⋙ F.rightDerivedFunctorPlus ≅
      (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙ Plus.Qh :=
  (NatIso.ofComponents (fun X ↦ asIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)))
      fun _ ↦ F.rightDerivedFunctorPlusUnit.naturality _).symm

/-- The right derived functor commutes with shifts. -/
@[implicit_reducible]
noncomputable def commShiftRightDerivedFunctorPlus : F.rightDerivedFunctorPlus.CommShift ℤ :=
  letI : Localization.Lifting (injectiveQh C) (MorphismProperty.isomorphisms _)
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙ Plus.Qh)
    F.rightDerivedFunctorPlus := ⟨injectiveQhCompRightDerivedIso F⟩
  Functor.commShiftOfLocalization (injectiveQh C) (MorphismProperty.isomorphisms _) ℤ
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙ Plus.Qh)
    F.rightDerivedFunctorPlus

attribute [local instance] commShiftRightDerivedFunctorPlus

instance : NatTrans.CommShift (injectiveQhCompRightDerivedIso F).hom ℤ :=
  letI : Localization.Lifting (injectiveQh C) (MorphismProperty.isomorphisms _)
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙ Plus.Qh)
    F.rightDerivedFunctorPlus := ⟨injectiveQhCompRightDerivedIso F⟩
  inferInstanceAs (NatTrans.CommShift (Localization.Lifting.iso (injectiveQh C)
    (MorphismProperty.isomorphisms _) ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙
      F.mapHomotopyCategoryPlus ⋙ Plus.Qh) F.rightDerivedFunctorPlus).hom ℤ)

/-- The right derived functor is triangulated. -/
instance isTriangulated_rightDerivedFunctorPlus : F.rightDerivedFunctorPlus.IsTriangulated :=
  Functor.isTriangulated_of_precomp_iso (injectiveQhCompRightDerivedIso F)

/-- The unit of the right derived functor commutes with shifts. -/
instance commShift_rightDerivedFunctorPlusUnit :
    NatTrans.CommShift F.rightDerivedFunctorPlusUnit ℤ := by
  have h : (InjectiveObject.ι C).mapHomotopyCategoryPlus.whiskerLeft F.rightDerivedFunctorPlusUnit =
      (injectiveQhCompRightDerivedIso F).inv ≫ (Functor.associator _ _ _).hom := by
    ext K : 2
    exact (Category.comp_id _).symm
  have : NatTrans.CommShift ((InjectiveObject.ι C).mapHomotopyCategoryPlus.whiskerLeft
      F.rightDerivedFunctorPlusUnit) ℤ := by
    rw [h]
    infer_instance
  refine commShift_of_whiskerLeft (InjectiveObject.ι C).mapHomotopyCategoryPlus _ fun K ↦ ?_
  let r : (HomotopyCategory.Plus.localizerMorphism C).RightResolution K := Classical.arbitrary _
  have : IsIso (Plus.Qh.map r.w) := Localization.inverts Plus.Qh _ _ r.hw
  exact ⟨r.X₁, r.w, inferInstanceAs (IsIso (F.rightDerivedFunctorPlus.map (Plus.Qh.map r.w)))⟩

/-- If a complex has no cohomology in degrees less than `n`, then neither has its image under a
right derived functor. -/
instance isGE_rightDerivedFunctorPlus_obj (K : Plus C) (n : ℤ) [K.IsGE n] :
    (F.rightDerivedFunctorPlus.obj K).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := Plus.exists_injective_nonempty_iso K n
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have : CochainComplex.IsStrictlyGE M.obj n :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj) n)
  have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj M.obj) n :=
    inferInstance
  have : ((F.mapHomotopyCategoryPlus ⋙ Plus.Qh).obj
      ((HomotopyCategory.Plus.quotient C).obj M)).IsGE n :=
    (Plus.isGE_ι_obj_iff _ _).1 (TStructure.t.isGE_of_iso
      ((quotientCompQhIso D).symm.app ((F.mapHomologicalComplex (.up ℤ)).obj M.obj)) n)
  exact Plus.TStructure.t.isGE_of_iso (asIso (F.rightDerivedFunctorPlusUnit.app
    ((HomotopyCategory.Plus.quotient C).obj M)) ≪≫ F.rightDerivedFunctorPlus.mapIso e) n

end Triangulated

section Comp

variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] [EnoughInjectives C]
  [EnoughInjectives D]

/-- The comparison morphism from the composition of two functors to the composition of their right
derived functors. -/
noncomputable def rightDerivedFunctorPlusCompUnit :
    (F ⋙ G).mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶
      Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv _ ≫
    F.mapHomotopyCategoryPlus.whiskerLeft G.rightDerivedFunctorPlusUnit ≫
      Functor.whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus

instance [F.PreservesInjectiveObjects] :
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (rightDerivedFunctorPlusCompUnit F G) (HomotopyCategory.Plus.quasiIso C) := by
  refine (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    fun X ↦ ?_
  have (n : ℤ) : Injective ((F.mapHomotopyCategoryPlus.obj
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)).obj.as.X n) :=
    F.injective_obj (((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X).obj.as.X n)
  have h₁ : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X))) := inferInstance
  have h₂ : IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)) := inferInstance
  dsimp [rightDerivedFunctorPlusCompUnit]
  infer_instance

/-- The right derived functor of a composition `F ⋙ G` such that `F` preserves injective objects is
the composition of the right derived functors. -/
noncomputable def rightDerivedFunctorPlusCompIso [F.PreservesInjectiveObjects] :
    F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ≅ (F ⋙ G).rightDerivedFunctorPlus :=
  Functor.rightDerivedUnique _ _ (rightDerivedFunctorPlusCompUnit F G)
    (F ⋙ G).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso C)

end Comp

section Iso

/-- Isomorphic functors induce isomorphic functors on bounded below complexes up to homotopy. -/
noncomputable def mapHomotopyCategoryPlusCongr {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) : F.mapHomotopyCategoryPlus ≅ G.mapHomotopyCategoryPlus :=
  Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι D)
    (Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι C)
      ⟨NatTrans.mapHomotopyCategory e.hom _, NatTrans.mapHomotopyCategory e.inv _,
        by simp [← NatTrans.mapHomotopyCategory_comp],
        by simp [← NatTrans.mapHomotopyCategory_comp]⟩)

variable [EnoughInjectives C]

/-- Isomorphic functors have isomorphic right derived functors. -/
noncomputable def rightDerivedFunctorPlusCongr {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso _ _ F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C)
    (Functor.isoWhiskerRight (mapHomotopyCategoryPlusCongr e) Plus.Qh)

variable (C) in
/-- The right derived functor of the identity is the identity. -/
noncomputable def rightDerivedFunctorPlusId : (𝟭 C).rightDerivedFunctorPlus ≅ 𝟭 (Plus C) :=
  let e : 𝟭 (HomotopyCategory C (.up ℤ)) ≅ (𝟭 C).mapHomotopyCategory (.up ℤ) :=
    Quotient.natIsoLift _ (Iso.refl _)
  let e' : 𝟭 (HomotopyCategory.Plus C) ≅ (𝟭 C).mapHomotopyCategoryPlus :=
    Functor.fullyFaithfulCancelRight (HomotopyCategory.Plus.ι C)
      (Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι C) e)
  have := Functor.isRightDerivedFunctor_of_inverts (L := Plus.Qh) (HomotopyCategory.Plus.quasiIso C)
    (𝟭 (Plus C)) (Functor.isoWhiskerRight e' Plus.Qh)
  Functor.rightDerivedUnique _ _ (𝟭 C).rightDerivedFunctorPlusUnit
    (Functor.isoWhiskerRight e' Plus.Qh).inv (HomotopyCategory.Plus.quasiIso C)

/-- The right derived functor of an equivalence is an equivalence. -/
instance isEquivalence_rightDerivedFunctorPlus [EnoughInjectives D] (F : C ⥤ D) [F.Additive]
    [F.IsEquivalence] : F.rightDerivedFunctorPlus.IsEquivalence := by
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.inv.Additive := F.asEquivalence.inverse_additive
  exact (CategoryTheory.Equivalence.mk F.rightDerivedFunctorPlus F.inv.rightDerivedFunctorPlus
    ((rightDerivedFunctorPlusId C).symm ≪≫
      rightDerivedFunctorPlusCongr (G := F ⋙ F.inv) F.asEquivalence.unitIso ≪≫
        (rightDerivedFunctorPlusCompIso F F.inv).symm)
    (rightDerivedFunctorPlusCompIso F.inv F ≪≫
      rightDerivedFunctorPlusCongr (F := F.inv ⋙ F) F.asEquivalence.counitIso ≪≫
        rightDerivedFunctorPlusId D)).isEquivalence_functor

end Iso

section Exact

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor maps quasi-isomorphisms of bounded below complexes to quasi-isomorphisms. -/
theorem isInvertedBy_mapHomotopyCategoryPlus_Qh :
    (HomotopyCategory.Plus.quasiIso C).IsInvertedBy (F.mapHomotopyCategoryPlus ⋙ Plus.Qh) := by
  intro K L f hf
  have : IsIso (Qh.map f.hom) :=
    Localization.inverts Qh (HomotopyCategory.quasiIso C (.up ℤ)) _ hf
  have : IsIso ((F.mapHomotopyCategory (.up ℤ) ⋙ Qh).map f.hom) :=
    (NatIso.isIso_map_iff F.mapDerivedCategoryFactorsh f.hom).1
      (inferInstanceAs (IsIso (F.mapDerivedCategory.map (Qh.map f.hom))))
  have : IsIso (Plus.ι.map ((F.mapHomotopyCategoryPlus ⋙ Plus.Qh).map f)) := this
  exact isIso_of_fully_faithful Plus.ι _

/-- An exact functor commutes with the cohomology of complexes in the derived category. -/
noncomputable def mapDerivedCategoryHomologyIso (n : ℤ) :
    F.mapDerivedCategory ⋙ homologyFunctor D n ≅ homologyFunctor C n ⋙ F :=
  letI : Localization.Lifting Q (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F) (homologyFunctor C n ⋙ F) :=
    ⟨Functor.isoWhiskerRight (homologyFunctorFactors C n) F⟩
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C (.up ℤ))
    ((F.mapHomologicalComplex (.up ℤ) ⋙ Q) ⋙ homologyFunctor D n)
    (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F) _ _
    ((F.mapHomologicalComplex (.up ℤ)).isoWhiskerLeft (homologyFunctorFactors D n) ≪≫
      (HomologicalComplex.shortComplexFunctor C (.up ℤ) n).isoWhiskerLeft
        (ShortComplex.homologyFunctorIso F))

/-- An exact functor on the bounded below derived categories extends the functor to complexes. -/
noncomputable def mapDerivedPlusSingleIso (n : ℤ) :
    Plus.singleFunctor C n ⋙ F.mapDerivedPlus ≅ F ⋙ Plus.singleFunctor D n :=
  Functor.fullyFaithfulCancelRight Plus.ι (F.mapDerivedCategorySingleFunctor n)

variable [EnoughInjectives C]

instance : IsIso F.rightDerivedFunctorPlusUnit :=
  Functor.isIso_of_isRightDerivedFunctor_of_inverts _ _ (isInvertedBy_mapHomotopyCategoryPlus_Qh F)

/-- The right derived functor of an exact functor applies the functor to all terms of complexes. -/
noncomputable def rightDerivedFunctorPlusCompιIso :
    F.rightDerivedFunctorPlus ⋙ Plus.ι ≅ Plus.ι ⋙ F.mapDerivedCategory :=
  letI : Localization.Lifting Plus.Qh (HomotopyCategory.Plus.quasiIso C)
      (F.mapHomotopyCategoryPlus ⋙ Plus.Qh) F.rightDerivedFunctorPlus :=
    ⟨(asIso F.rightDerivedFunctorPlusUnit).symm⟩
  letI : Localization.Lifting Plus.Qh (HomotopyCategory.Plus.quasiIso C)
      (HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh)
      (Plus.ι ⋙ F.mapDerivedCategory) :=
    ⟨(HomotopyCategory.Plus.ι C).isoWhiskerLeft F.mapDerivedCategoryFactorsh⟩
  Localization.liftNatIso Plus.Qh (HomotopyCategory.Plus.quasiIso C)
    ((F.mapHomotopyCategoryPlus ⋙ Plus.Qh) ⋙ Plus.ι)
    (HomotopyCategory.Plus.ι C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh) _ _ (Iso.refl _)

/-- The right derived functor of an exact functor commutes with cohomology. -/
noncomputable def rightDerivedFunctorPlusHomologyIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n ≅ Plus.homologyFunctor C n ⋙ F :=
  Functor.isoWhiskerRight (rightDerivedFunctorPlusCompιIso F) (homologyFunctor D n) ≪≫
    Plus.ι.isoWhiskerLeft (mapDerivedCategoryHomologyIso F n)

/-- The right derived functor of an exact functor extends the functor to complexes. -/
noncomputable def rightDerivedFunctorPlusSingleIso (n : ℤ) :
    Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ≅ F ⋙ Plus.singleFunctor D n :=
  Functor.fullyFaithfulCancelRight Plus.ι
    ((Plus.singleFunctor C n).isoWhiskerLeft (rightDerivedFunctorPlusCompιIso F) ≪≫
      F.mapDerivedCategorySingleFunctor n)

end Exact

end ComparisonTheorems.GeometricCanonicalBasis
