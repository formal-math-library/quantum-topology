import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Exact adjoint functors on derived categories

An adjunction between exact functors `G ⊣ F` induces one on the bounded below derived categories.
Let `σ : U ⟶ T ⋙ F` be a map of exact functors whose adjunct `U ⋙ G ⟶ T` is an isomorphism on the
cohomology of a complex `K`. Then the maps from `T K` to a complex `L` are the maps from `U K` to
`F L`.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.exactPlus`: the adjunction.
* `FurtherNotions.WebsterWilliamson.bijective_comp_map`: the maps of complexes.
-/

open CategoryTheory Limits DerivedCategory WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C]

theorem homotopyMap_eq {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive] (adj : G ⊣ F) (T : C ⥤ B)
    (U : C ⥤ A) [T.Additive] [U.Additive] (σ : U ⟶ T ⋙ F) (s : U ⋙ G ⟶ T)
    (h : ∀ M, adj.unit.app (U.obj M) ≫ F.map (s.app M) = σ.app M) (K : HomotopyCategory.Plus C) :
    (homotopyMap σ).app K = adj.mapHomotopyPlus.unit.app (U.mapHomotopyCategoryPlus.obj K) ≫
      F.mapHomotopyCategoryPlus.map ((homotopyMap s).app K) := by
  obtain ⟨K, hK⟩ := K
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans ?_ ((HomotopyCategory.quotient A (.up ℤ)).map_comp _ _)
  exact congrArg (HomotopyCategory.quotient A (.up ℤ)).map
    (HomologicalComplex.hom_ext _ _ fun i ↦ (h (K.X i)).symm)

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

section

variable {F G : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A transformation of exact functors that is an isomorphism on the cohomology of a complex is an
isomorphism on the complex. -/
theorem isIso_mapDerivedPlus_app (s : F ⟶ G) {K : Plus A}
    (h : ∀ n, IsIso (s.app ((Plus.homologyFunctor A n).obj K))) :
    IsIso ((NatTrans.mapDerivedPlus s).app K) := by
  let E : ComposableArrows (A ⥤ B) 1 := ComposableArrows.mk₁ s
  have : ∀ c, (E.obj c).Additive := fun c ↦ by
    fin_cases c
    · exact inferInstanceAs F.Additive
    · exact inferInstanceAs G.Additive
  have : ∀ c, PreservesFiniteLimits (E.obj c) := fun c ↦ by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteLimits F)
    · exact inferInstanceAs (PreservesFiniteLimits G)
  have : ∀ c, PreservesFiniteColimits (E.obj c) := fun c ↦ by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteColimits F)
    · exact inferInstanceAs (PreservesFiniteColimits G)
  refine (DerivedCategory.Plus.isIso_iff _).2 fun n ↦ ?_
  have e := LanglandsSatake.mapDerivedHomologyIso_hom_naturality E
    (homOfLE (by decide) : (0 : Fin 2) ⟶ 1) n K.obj
  have h₁ : IsIso ((homologyFunctor B n).map ((NatTrans.mapDerived s).app K.obj)) := by
    have h₂ : IsIso ((F.mapDerivedHomologyIso n).hom.app K.obj ≫
      s.app ((homologyFunctor A n).obj K.obj)) := IsIso.comp_isIso' inferInstance (h n)
    have h₃ : (homologyFunctor B n).map ((NatTrans.mapDerived s).app K.obj) ≫
        (G.mapDerivedHomologyIso n).hom.app K.obj = _ := e
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((G.mapDerivedHomologyIso n).hom.app K.obj) _
      (h₃ ▸ h₂)
  rwa [← NatTrans.ι_map_mapDerivedPlus_app] at h₁

end

variable {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (adj : G ⊣ F)

instance : CatCommSq G.mapHomotopyCategoryPlus Plus.Qh Plus.Qh G.mapDerivedPlus :=
  ⟨G.mapDerivedPlusFactors.symm⟩

/-- Exact adjoint functors are adjoint on bounded below derived categories. -/
def exactPlus : G.mapDerivedPlus ⊣ F.mapDerivedPlus :=
  adj.mapHomotopyPlus.localization Plus.Qh (HomotopyCategory.Plus.quasiIso A) Plus.Qh
    (HomotopyCategory.Plus.quasiIso B) _ _

variable (T : C ⥤ B) (U : C ⥤ A) [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits (T ⋙ F)] [PreservesFiniteColimits (T ⋙ F)]
  [PreservesFiniteLimits (U ⋙ G)] [PreservesFiniteColimits (U ⋙ G)]
  (σ : U ⟶ T ⋙ F) (s : U ⋙ G ⟶ T) (h : ∀ M, adj.unit.app (U.obj M) ≫ F.map (s.app M) = σ.app M)

include h in
theorem exactPlus_homEquiv (K : Plus C) :
    (exactPlus adj).homEquiv _ _ ((U.mapDerivedPlusComp G).inv.app K ≫
      (NatTrans.mapDerivedPlus s).app K) =
        (NatTrans.mapDerivedPlus σ).app K ≫ (T.mapDerivedPlusComp F).hom.app K := by
  let α := Functor.whiskerLeft U.mapDerivedPlus (exactPlus adj).unit ≫
    Functor.whiskerRight ((U.mapDerivedPlusComp G).inv ≫ NatTrans.mapDerivedPlus s) F.mapDerivedPlus
  let β := NatTrans.mapDerivedPlus σ ≫ (T.mapDerivedPlusComp F).hom
  suffices α = β from (Adjunction.homEquiv_unit ..).trans (congr_app this K)
  refine Localization.natTrans_ext Plus.Qh (HomotopyCategory.Plus.quasiIso C) fun K ↦ ?_
  have h₁ := (exactPlus adj).unit.naturality (U.mapDerivedPlusFactors.hom.app K)
  have h₂ : (exactPlus adj).unit.app (Plus.Qh.obj (U.mapHomotopyCategoryPlus.obj K)) =
      Plus.Qh.map (adj.mapHomotopyPlus.unit.app (U.mapHomotopyCategoryPlus.obj K)) ≫
        F.mapDerivedPlusFactors.inv.app _ ≫ F.mapDerivedPlus.map
          (G.mapDerivedPlusFactors.inv.app (U.mapHomotopyCategoryPlus.obj K)) :=
    Adjunction.localization_unit_app ..
  have h₃ := mapDerivedPlusComp_app_Qh U G K
  have h₄ := mapDerivedPlus_app_Qh s K
  have h₅ := mapDerivedPlus_app_Qh σ K
  have h₆ := mapDerivedPlusComp_app_Qh T F K
  have h₇ := F.mapDerivedPlusFactors.hom.naturality ((homotopyMap s).app K)
  rw [← cancel_mono (F.mapDerivedPlus.map (T.mapDerivedPlusFactors.hom.app K) ≫
    F.mapDerivedPlusFactors.hom.app (T.mapHomotopyCategoryPlus.obj K))]
  have e₁ : β.app (Plus.Qh.obj K) ≫ (F.mapDerivedPlus.map (T.mapDerivedPlusFactors.hom.app K) ≫
      F.mapDerivedPlusFactors.hom.app (T.mapHomotopyCategoryPlus.obj K)) =
        U.mapDerivedPlusFactors.hom.app K ≫ Plus.Qh.map ((homotopyMap σ).app K) := by
    rw [← h₆, ← h₅]
    refine (Category.assoc _ _ _).trans (congrArg _ ?_)
    exact (Iso.hom_inv_id_app_assoc (T.mapDerivedPlusComp F) _ _)
  have e₂ : α.app (Plus.Qh.obj K) ≫ (F.mapDerivedPlus.map (T.mapDerivedPlusFactors.hom.app K) ≫
      F.mapDerivedPlusFactors.hom.app (T.mapHomotopyCategoryPlus.obj K)) =
        U.mapDerivedPlusFactors.hom.app K ≫ Plus.Qh.map ((homotopyMap σ).app K) := by
    have h₈ : ((U.mapDerivedPlusComp G).inv.app (Plus.Qh.obj K) ≫
        (NatTrans.mapDerivedPlus s).app (Plus.Qh.obj K)) ≫ T.mapDerivedPlusFactors.hom.app K =
          G.mapDerivedPlus.map (U.mapDerivedPlusFactors.hom.app K) ≫
            G.mapDerivedPlusFactors.hom.app _ ≫ Plus.Qh.map ((homotopyMap s).app K) := by
      rw [Category.assoc, h₄, reassoc_of% h₃]
      exact Category.assoc _ _ _
    have h₉ : α.app (Plus.Qh.obj K) ≫ F.mapDerivedPlus.map (T.mapDerivedPlusFactors.hom.app K) =
      (exactPlus adj).unit.app _ ≫ F.mapDerivedPlus.map
        (G.mapDerivedPlus.map (U.mapDerivedPlusFactors.hom.app K) ≫
            G.mapDerivedPlusFactors.hom.app _ ≫ Plus.Qh.map ((homotopyMap s).app K)) := by
      rw [← h₈]
      exact (Category.assoc _ _ _).trans (congrArg _ (F.mapDerivedPlus.map_comp _ _).symm)
    have h₁' : (exactPlus adj).unit.app (U.mapDerivedPlus.obj (Plus.Qh.obj K)) ≫
        F.mapDerivedPlus.map (G.mapDerivedPlus.map (U.mapDerivedPlusFactors.hom.app K)) =
          U.mapDerivedPlusFactors.hom.app K ≫
            (exactPlus adj).unit.app (Plus.Qh.obj (U.mapHomotopyCategoryPlus.obj K)) := h₁.symm
    rw [reassoc_of% h₉, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      reassoc_of% h₁', h₂]
    have h₈' : F.mapDerivedPlus.map
        (G.mapDerivedPlusFactors.inv.app (U.mapHomotopyCategoryPlus.obj K)) ≫ F.mapDerivedPlus.map
          (G.mapDerivedPlusFactors.hom.app (U.mapHomotopyCategoryPlus.obj K)) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app]
      exact F.mapDerivedPlus.map_id _
    have h₇' : F.mapDerivedPlusFactors.inv.app _ ≫ F.mapDerivedPlus.map
        (Plus.Qh.map ((homotopyMap s).app K)) ≫ F.mapDerivedPlusFactors.hom.app
          (T.mapHomotopyCategoryPlus.obj K) =
            Plus.Qh.map (F.mapHomotopyCategoryPlus.map ((homotopyMap s).app K)) :=
      (congrArg (_ ≫ ·) h₇).trans (Iso.inv_hom_id_app_assoc F.mapDerivedPlusFactors _ _)
    have h₀ := homotopyMap_eq adj T U σ s h K
    simp only [Category.assoc]
    rw [reassoc_of% h₈']
    refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) h₇').trans ?_)
    rw [h₀]
    exact (Plus.Qh.map_comp _ _).symm
  exact e₂.trans e₁.symm

include h in
theorem bijective_comp_map {K : Plus C} (hK : ∀ n, IsIso (s.app ((Plus.homologyFunctor C n).obj K)))
    (L : Plus B) : Function.Bijective fun f : T.mapDerivedPlus.obj K ⟶ L ↦
      (NatTrans.mapDerivedPlus σ).app K ≫ (T.mapDerivedPlusComp F).hom.app K ≫
        F.mapDerivedPlus.map f := by
  have := isIso_mapDerivedPlus_app s hK
  let e := asIso ((U.mapDerivedPlusComp G).inv.app K ≫ (NatTrans.mapDerivedPlus s).app K)
  refine Eq.mp (congrArg Function.Bijective (funext fun f ↦ ?_))
    ((((exactPlus adj).homEquiv _ _).bijective).comp (e.homFromEquiv (Z := L)).symm.bijective)
  exact ((exactPlus adj).homEquiv_naturality_right _ f).trans
    ((congrArg (· ≫ _) (exactPlus_homEquiv adj T U σ s h K)).trans (Category.assoc _ _ _))

end FurtherNotions.WebsterWilliamson
