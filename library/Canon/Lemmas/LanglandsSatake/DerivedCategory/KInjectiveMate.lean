import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates on derived categories

Let `F ⊣ G` and `F' ⊣ G'` be adjunctions with `F`, `F'` exact, let `a`, `b` be exact functors and
`θ : a ⋙ F' ⟶ F ⋙ b`. Then `θ` passes to derived categories and has a mate
`RG ⋙ a ⟶ b ⋙ RG'`. At a complex whose terms compute both derived functors the mate is the
underived one, so it is invertible if that is invertible on the terms. The adjunct of the image
`θ ≫ b x` of a map `x : F X ⟶ Y` is the image of the adjunct of `x` followed by the mate.

## Main definitions

* `LanglandsSatake.derivedSquare`: the derived transformation.
* `LanglandsSatake.derivedMate`: its mate.

## Main results

* `LanglandsSatake.homEquiv_derivedSquare_comp`: adjuncts of images.
* `LanglandsSatake.homEquiv_mapDerivedCategory_Qh`: the adjunction on a complex.
* `LanglandsSatake.isIso_derivedMate_app`: invertibility from the underived mate.
-/

noncomputable section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits DerivedCategory

namespace LanglandsSatake

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

section Adjunct

variable {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] (adj : F ⊣ G)
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [(Qh (C := B)).IsLeftAdjoint]

/-- On complexes the derived adjunction is the adjunction on the homotopy categories followed by
the map to the derived right adjoint. -/
theorem homEquiv_mapDerivedCategory_Qh {P : HomotopyCategory A (ComplexShape.up ℤ)}
    {J : HomotopyCategory B (ComplexShape.up ℤ)}
    (ψ : (F.mapHomotopyCategory (ComplexShape.up ℤ)).obj P ⟶ J) :
    adj.mapDerivedCategory.homEquiv (Qh.obj P) (Qh.obj J)
        (F.mapDerivedCategoryFactorsh.hom.app P ≫ Qh.map ψ) =
      Qh.map (adj.mapHomotopyCategory.homEquiv P J ψ) ≫
        Qh.map ((G.mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit.app J)) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h := (Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit.naturality ψ
  dsimp at h
  simp [Adjunction.mapDerivedCategory, Adjunction.ofLocalizationComp,
    Adjunction.localizationCompUnit_app, Adjunction.ofNatIsoRight, Adjunction.ofNatIsoLeft,
    kInjectiveDerived]
  simp only [← CategoryTheory.Functor.map_comp]
  exact congrArg (fun e => Qh.map (_ ≫ (G.mapHomotopyCategory (ComplexShape.up ℤ)).map e)) h.symm

end Adjunct

variable {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasDerivedCategory.{w₃} A']
  {B' : Type u₄} [Category.{v₄} B'] [Abelian B'] [HasDerivedCategory.{w₄} B']
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
  {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F'.Additive] [G'.Additive]
  (adj : F ⊣ G) (adj' : F' ⊣ G')
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint]
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : B ⥤ B'} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ F' ⟶ F ⋙ b)

/-- A map between composites of exact functors, on the homotopy categories. -/
def homotopySquare : a.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      F'.mapHomotopyCategory (ComplexShape.up ℤ) ⟶
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ b.mapHomotopyCategory (ComplexShape.up ℤ) :=
  (Functor.mapHomotopyCategoryCompIso (Iso.refl (a ⋙ F')) _).hom ≫
    NatTrans.mapHomotopyCategory θ _ ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ b)) _).inv

/-- The derived functors of a composite, on the homotopy category. -/
def squareFactors : Qh ⋙ a.mapDerivedCategory ⋙ F'.mapDerivedCategory ≅
    (a.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ F'.mapHomotopyCategory (ComplexShape.up ℤ)) ⋙
      Qh :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a.mapDerivedCategoryFactorsh _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ F'.mapDerivedCategoryFactorsh ≪≫
      (Functor.associator _ _ _).symm

/-- A map between composites of exact functors, on the derived categories. -/
def derivedSquare : a.mapDerivedCategory ⋙ F'.mapDerivedCategory ⟶
    F.mapDerivedCategory ⋙ b.mapDerivedCategory :=
  letI : Localization.Lifting Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      (Qh ⋙ a.mapDerivedCategory ⋙ F'.mapDerivedCategory)
      (a.mapDerivedCategory ⋙ F'.mapDerivedCategory) := ⟨Iso.refl _⟩
  letI : Localization.Lifting Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      (Qh ⋙ F.mapDerivedCategory ⋙ b.mapDerivedCategory)
      (F.mapDerivedCategory ⋙ b.mapDerivedCategory) := ⟨Iso.refl _⟩
  Localization.liftNatTrans Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (Qh ⋙ a.mapDerivedCategory ⋙ F'.mapDerivedCategory)
    (Qh ⋙ F.mapDerivedCategory ⋙ b.mapDerivedCategory) _ _
    (squareFactors.hom ≫ Functor.whiskerRight (homotopySquare θ) Qh ≫ squareFactors.inv)

omit [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint] in
/-- The derived square at a complex. -/
theorem derivedSquare_app (P : HomotopyCategory A (ComplexShape.up ℤ)) :
    (derivedSquare θ).app (Qh.obj P) =
      F'.mapDerivedCategory.map (a.mapDerivedCategoryFactorsh.hom.app P) ≫
        F'.mapDerivedCategoryFactorsh.hom.app _ ≫ Qh.map ((homotopySquare θ).app P) ≫
        b.mapDerivedCategoryFactorsh.inv.app _ ≫
        b.mapDerivedCategory.map (F.mapDerivedCategoryFactorsh.inv.app P) := by
  simp [derivedSquare, squareFactors, Localization.Lifting.iso]

/-- The mate `RG ⋙ a ⟶ b ⋙ RG'` of the derived square. -/
def derivedMate : kInjectiveDerived G ⋙ a.mapDerivedCategory ⟶
    b.mapDerivedCategory ⋙ kInjectiveDerived G' :=
  (mateEquiv adj.mapDerivedCategory adj'.mapDerivedCategory
    (TwoSquare.mk _ _ _ _ (derivedSquare θ))).natTrans

/-- **The adjunct of an image** is the image of the adjunct followed by the mate. -/
theorem homEquiv_derivedSquare_comp {X : DerivedCategory A} {Y : DerivedCategory B}
    (x : F.mapDerivedCategory.obj X ⟶ Y) :
    adj'.mapDerivedCategory.homEquiv _ _ ((derivedSquare θ).app X ≫ b.mapDerivedCategory.map x) =
      a.mapDerivedCategory.map (adj.mapDerivedCategory.homEquiv X Y x) ≫
        (derivedMate adj adj' θ).app Y := by
  have h := unit_mateEquiv adj.mapDerivedCategory adj'.mapDerivedCategory
    (TwoSquare.mk _ _ _ _ (derivedSquare θ)) X
  have hn := (derivedMate adj adj' θ).naturality x
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  dsimp [derivedMate] at h hn ⊢
  rw [hn, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h.symm

/-- The mate on the homotopy categories. -/
def homotopyMate : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      a.mapHomotopyCategory (ComplexShape.up ℤ) ⟶
    b.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ G'.mapHomotopyCategory (ComplexShape.up ℤ) :=
  (mateEquiv adj.mapHomotopyCategory adj'.mapHomotopyCategory
    (TwoSquare.mk _ _ _ _ (homotopySquare θ))).natTrans

/-- The map of the derived functor at a complex. -/
def derivedUnitApp (G : B ⥤ A) [G.Additive] (J : HomotopyCategory B (ComplexShape.up ℤ)) :
    Qh.obj ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj J) ⟶
      (kInjectiveDerived G).obj (Qh.obj J) :=
  Qh.map ((G.mapHomotopyCategory (ComplexShape.up ℤ)).map
    ((Adjunction.ofIsLeftAdjoint (Qh (C := B))).unit.app J))

/-- At a complex the derived mate is the mate on the homotopy categories. -/
theorem map_derivedUnitApp_derivedMate (J : HomotopyCategory B (ComplexShape.up ℤ)) :
    a.mapDerivedCategory.map (derivedUnitApp G J) ≫ (derivedMate adj adj' θ).app (Qh.obj J) =
      a.mapDerivedCategoryFactorsh.hom.app _ ≫ Qh.map ((homotopyMate adj adj' θ).app J) ≫
        derivedUnitApp G' ((b.mapHomotopyCategory (ComplexShape.up ℤ)).obj J) ≫
        (kInjectiveDerived G').map (b.mapDerivedCategoryFactorsh.inv.app J) := by
  let ψ : (F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
      ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj J) ⟶ J :=
    adj.mapHomotopyCategory.counit.app J
  have hε : adj.mapHomotopyCategory.homEquiv _ J ψ = 𝟙 _ := by
    simp [ψ, Adjunction.homEquiv_unit]
  have h₁ := homEquiv_mapDerivedCategory_Qh adj ψ
  rw [hε, CategoryTheory.Functor.map_id, Category.id_comp] at h₁
  have h₂ := homEquiv_derivedSquare_comp adj adj' θ
    (F.mapDerivedCategoryFactorsh.hom.app _ ≫ Qh.map ψ)
  rw [h₁] at h₂
  refine h₂.symm.trans ?_
  have h₃ := homEquiv_mapDerivedCategory_Qh adj'
    ((homotopySquare θ).app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj J) ≫
      (b.mapHomotopyCategory (ComplexShape.up ℤ)).map ψ)
  have h₄ : adj'.mapHomotopyCategory.homEquiv _ _
      ((homotopySquare θ).app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj J) ≫
        (b.mapHomotopyCategory (ComplexShape.up ℤ)).map ψ) =
      (homotopyMate adj adj' θ).app J := by
    refine (Equiv.eq_symm_apply _).1 ?_
    rw [Adjunction.homEquiv_counit]
    exact (mateEquiv_counit adj.mapHomotopyCategory adj'.mapHomotopyCategory
      (TwoSquare.mk _ _ _ _ (homotopySquare θ)) J).symm
  rw [h₄] at h₃
  have h₅ : (derivedSquare θ).app (Qh.obj ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj J)) ≫
      b.mapDerivedCategory.map (F.mapDerivedCategoryFactorsh.hom.app _ ≫ Qh.map ψ) =
      F'.mapDerivedCategory.map (a.mapDerivedCategoryFactorsh.hom.app _) ≫
        (F'.mapDerivedCategoryFactorsh.hom.app _ ≫ Qh.map
          ((homotopySquare θ).app ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj J) ≫
            (b.mapHomotopyCategory (ComplexShape.up ℤ)).map ψ)) ≫
        b.mapDerivedCategoryFactorsh.inv.app J := by
    have e := b.mapDerivedCategoryFactorsh.inv.naturality ψ
    dsimp at e
    rw [derivedSquare_app]
    simp only [Functor.map_comp, Category.assoc]
    rw [← b.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app]
    erw [b.mapDerivedCategory.map_id, Category.id_comp]
    erw [e]
  erw [h₅]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  erw [h₃]
  simp only [Category.assoc, derivedUnitApp]

/-- **The derived mate is invertible** at a complex that computes both derived functors and on
which the mate of the homotopy categories is invertible. -/
theorem isIso_derivedMate_app (J : HomotopyCategory B (ComplexShape.up ℤ))
    (h₁ : IsIso (derivedUnitApp G J))
    (h₂ : IsIso (derivedUnitApp G' ((b.mapHomotopyCategory (ComplexShape.up ℤ)).obj J)))
    (h₃ : IsIso (Qh.map ((homotopyMate adj adj' θ).app J))) :
    IsIso ((derivedMate adj adj' θ).app (Qh.obj J)) := by
  have h := map_derivedUnitApp_derivedMate adj adj' θ J
  have : IsIso (a.mapDerivedCategory.map (derivedUnitApp G J) ≫
      (derivedMate adj adj' θ).app (Qh.obj J)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (a.mapDerivedCategory.map (derivedUnitApp G J)) _

end LanglandsSatake

end
