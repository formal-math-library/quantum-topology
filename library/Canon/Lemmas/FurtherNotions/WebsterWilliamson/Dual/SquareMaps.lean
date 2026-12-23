import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConnectingMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison

/-!
# Maps of exact functors and isomorphisms of composites

Isomorphisms of composites of exact functors, on derived categories, are natural for maps of exact
functors, and compatible with the identity of the derived category.

## Main results

* `FurtherNotions.WebsterWilliamson.map_mapDerivedPlus_app`: maps of exact functors.
* `FurtherNotions.WebsterWilliamson.map_mapDerivedPlusId_app`: the identity.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory A'] [HasDerivedCategory B'] {H : A ⥤ A'} [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

section Maps

variable {K : B ⥤ B'} {F G : A ⥤ B} {F' G' : A' ⥤ B'} [K.Additive] [PreservesFiniteLimits K]
  [PreservesFiniteColimits K] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [F'.Additive]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] [G'.Additive] [PreservesFiniteLimits G']
  [PreservesFiniteColimits G'] (e : F ⋙ K ≅ H ⋙ F') (i : G ⋙ K ≅ H ⋙ G') {α : F ⟶ G}
  {β : F' ⟶ G'} (h : ∀ X, K.map (α.app X) ≫ i.hom.app X = e.hom.app X ≫ β.app (H.obj X))

include h

theorem map_mapDerived_app (X : DerivedCategory A) :
    K.mapDerivedCategory.map ((NatTrans.mapDerived α).app X) ≫ (unboundedSquare i).hom.app X =
      (unboundedSquare e).hom.app X ≫
        (NatTrans.mapDerived β).app (H.mapDerivedCategory.obj X) := by
  let L := Functor.whiskerRight (NatTrans.mapDerived α) K.mapDerivedCategory ≫
    (unboundedSquare i).hom
  let R := (unboundedSquare e).hom ≫
    Functor.whiskerLeft H.mapDerivedCategory (NatTrans.mapDerived β)
  suffices L = R from congr_app this X
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    fun C ↦ ?_
  let D := (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  have h₁ := unboundedSquare_app_Q e C
  have h₂ := unboundedSquare_app_Q i C
  have h₃ := (NatTrans.mapDerived β).naturality (H.mapDerivedCategoryFactors.hom.app C)
  have h₄ := NatTrans.mapDerived_app α C
  have h₅ := NatTrans.mapDerived_app β D
  have h₆ := K.mapDerivedCategoryFactors.hom.naturality
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app C)
  have h₇ : Q.map ((K.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app C)) ≫
      Q.map ((NatTrans.mapHomologicalComplex i.hom (ComplexShape.up ℤ)).app C) =
      Q.map ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app C) ≫
      Q.map ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app D) := by
    refine (Q.map_comp _ _).symm.trans (Eq.trans (congrArg Q.map ?_) (Q.map_comp _ _))
    exact HomologicalComplex.hom_ext _ _ fun n ↦ h (C.X n)
  have key {PF RF PG RG : DerivedCategory B} {T : DerivedCategory B ⥤ DerivedCategory B'}
      {UF UG MF MG NF NG VF VG : DerivedCategory B'} {a : PF ⟶ PG} {f : PF ⟶ RF} {q : RF ⟶ RG}
      (g : PG ≅ RG) {κF : T.obj RF ⟶ UF} {κG : T.obj RG ⟶ UG} {q' : UF ⟶ UG} {sF : T.obj PF ⟶ MF}
      {sG : T.obj PG ⟶ MG} {mF : MF ⟶ NF} {mG : MG ⟶ NG} {nF : NF ⟶ VF} (nG : NG ≅ VG)
      {eC : UF ⟶ VF} {iC : UG ⟶ VG} {bC : VF ⟶ VG} {bM : MF ⟶ MG} {bN : NF ⟶ NG} (hm : IsIso mG)
      (h₁ : sF ≫ mF ≫ nF = T.map f ≫ κF ≫ eC) (h₂ : sG ≫ mG ≫ nG.hom = T.map g.hom ≫ κG ≫ iC)
      (h₃ : mF ≫ bN = bM ≫ mG) (h₄ : a = f ≫ q ≫ g.inv) (h₅ : bN = nF ≫ bC ≫ nG.inv)
      (h₆ : T.map q ≫ κG = κF ≫ q') (h₇ : q' ≫ iC = eC ≫ bC) : T.map a ≫ sG = sF ≫ bM := by
    rw [← cancel_mono mG, ← cancel_mono nG.hom]
    simp only [Category.assoc]
    rw [h₂, ← reassoc_of% h₃, h₅, h₄]
    simp only [Category.assoc, Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
    rw [← T.map_comp_assoc g.inv, g.inv_hom_id, T.map_id, Category.id_comp, reassoc_of% h₆, h₇,
      reassoc_of% h₁]
  exact key (G.mapDerivedCategoryFactors.app C) (G'.mapDerivedCategoryFactors.app D)
    inferInstance h₁ h₂ h₃ h₄ h₅ h₆ h₇

/-- The isomorphisms of composites are natural for maps of exact functors. -/
theorem map_mapDerivedPlus_app (X : DerivedCategory.Plus A) :
    K.mapDerivedPlus.map ((NatTrans.mapDerivedPlus α).app X) ≫
        (Functor.mapDerivedPlusSquare _ _ _ _ i).hom.app X =
      (Functor.mapDerivedPlusSquare _ _ _ _ e).hom.app X ≫
        (NatTrans.mapDerivedPlus β).app (H.mapDerivedPlus.obj X) := by
  refine DerivedCategory.Plus.ι.map_injective ?_
  refine (DerivedCategory.Plus.ι.map_comp _ _).trans
    (Eq.trans ?_ (DerivedCategory.Plus.ι.map_comp _ _).symm)
  exact (congrArg₂ (· ≫ ·) (congrArg K.mapDerivedCategory.map
    (NatTrans.ι_map_mapDerivedPlus_app α X)) (ι_map_mapDerivedPlusSquare i X)).trans
      ((map_mapDerived_app e i h X.obj).trans (congrArg₂ (· ≫ ·)
        (ι_map_mapDerivedPlusSquare e X).symm
          (NatTrans.ι_map_mapDerivedPlus_app β (H.mapDerivedPlus.obj X)).symm))

end Maps

section Identity

/-- The identity of bounded below derived categories is the one of derived categories. -/
theorem ι_map_mapDerivedPlusId_app (X : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((Functor.mapDerivedPlusId A).hom.app X) =
      Functor.mapDerivedId.hom.app X.obj :=
  (TStructure.t.plus.fullyFaithfulι.map_preimage _).trans
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _))

variable (e : 𝟭 A ⋙ H ≅ H ⋙ 𝟭 A') (h : ∀ X, e.hom.app X = 𝟙 (H.obj X))

include h

theorem map_mapDerivedId_app (X : DerivedCategory A) :
    H.mapDerivedCategory.map (Functor.mapDerivedId.hom.app X) =
      (unboundedSquare e).hom.app X ≫
        Functor.mapDerivedId.hom.app (H.mapDerivedCategory.obj X) := by
  let L := Functor.whiskerRight Functor.mapDerivedId.hom H.mapDerivedCategory
  let R := (unboundedSquare e).hom ≫
    Functor.whiskerLeft H.mapDerivedCategory Functor.mapDerivedId.hom
  suffices L = R from congr_app this X
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    fun C ↦ ?_
  let D := (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  have h₁ := unboundedSquare_app_Q e C
  have h₂ := WebsterWilliamson.mapDerivedId_app_Q C
  have h₃ := WebsterWilliamson.mapDerivedId_app_Q D
  have h₄ := (Functor.mapDerivedId (A := A')).hom.naturality (H.mapDerivedCategoryFactors.hom.app C)
  have h₅ : (NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app C = 𝟙 D :=
    HomologicalComplex.hom_ext _ _ fun n ↦ h (C.X n)
  have key {X₁ X₂ Y₁ Y₂ Z : DerivedCategory A'} {p p' : X₁ ⟶ X₂} (t : X₂ ≅ Z) {s : X₁ ⟶ Y₁}
      {c : Y₁ ⟶ X₂} {m : Y₁ ⟶ Y₂} {n c' : Y₂ ⟶ Z} {i : Z ⟶ Z} (h₁ : s ≫ m ≫ n = p' ≫ t.hom ≫ i)
      (h₂ : p = p') (h₃ : c' = n) (h₄ : m ≫ c' = c ≫ t.hom) (h₅ : i = 𝟙 Z) : p = s ≫ c := by
    rw [← cancel_mono t.hom, Category.assoc, ← h₄, h₃, h₁, h₅, h₂, Category.comp_id]
  exact key (H.mapDerivedCategoryFactors.app C) h₁ (congrArg H.mapDerivedCategory.map h₂) h₃ h₄
    ((congrArg Q.map h₅).trans (Q.map_id D))

/-- An exact functor respects the identity. -/
theorem map_mapDerivedPlusId_app (X : DerivedCategory.Plus A) :
    H.mapDerivedPlus.map ((Functor.mapDerivedPlusId A).hom.app X) =
      (Functor.mapDerivedPlusSquare _ _ _ _ e).hom.app X ≫
        (Functor.mapDerivedPlusId A').hom.app (H.mapDerivedPlus.obj X) := by
  refine DerivedCategory.Plus.ι.map_injective ?_
  refine Eq.trans ?_ (DerivedCategory.Plus.ι.map_comp _ _).symm
  exact (congrArg H.mapDerivedCategory.map (ι_map_mapDerivedPlusId_app X)).trans
    ((map_mapDerivedId_app e h X.obj).trans (congrArg₂ (· ≫ ·) (ι_map_mapDerivedPlusSquare e X).symm
      (ι_map_mapDerivedPlusId_app (H.mapDerivedPlus.obj X)).symm))

end Identity

end FurtherNotions.WebsterWilliamson
