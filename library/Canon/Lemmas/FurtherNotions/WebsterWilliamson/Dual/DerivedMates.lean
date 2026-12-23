import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedSingle
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Mates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChangeCoherence

/-!
# Mates of derived functors

Let the two sides of a square of exact functors be isomorphic to the same functor, and let its mate
be an isomorphism. Then the mate of the square of derived functors is an isomorphism, if one of the
functors carries injective objects to acyclic ones.

## Main definitions

* `FurtherNotions.WebsterWilliamson.squareOfIso c c'`: the square.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_mateEquiv_derivedPlus`
-/

open CategoryTheory Limits DerivedCategory ComparisonTheorems.GeometricCanonicalBasis WebsterWilliamson
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The two sides of a square of functors that are isomorphic to the same functor. -/
abbrev squareOfIso {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
    {L : C ⥤ D} {L' : C' ⥤ D'} {G : C ⥤ C'} {H : D ⥤ D'} {M : C ⥤ D'} (c : G ⋙ L' ≅ M)
    (c' : L ⋙ H ≅ M) : TwoSquare G L L' H :=
  .mk _ _ _ _ (c ≪≫ c'.symm).hom

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B'] {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  (adj : L ⊣ R) {L' : A' ⥤ B'} {R' : B' ⥤ A'} [L'.Additive] [R'.Additive] (adj' : L' ⊣ R')
  {G : A ⥤ A'} {H : B ⥤ B'} {M : A ⥤ B'} [G.Additive] [H.Additive] [M.Additive]
  (c : G ⋙ L' ≅ M) (c' : L ⋙ H ≅ M)

omit [Abelian A'] [L'.Additive] [G.Additive] [R'.Additive] [R.Additive] in
/-- The composition of functors on complexes up to homotopy is the one on complexes. -/
theorem mapHomotopyCategoryPlusCompIso_inv_app_hom (K : HomotopyCategory.Plus A) :
    ((Functor.mapHomotopyCategoryPlusCompIso c').inv.app K).hom =
      (HomotopyCategory.quotient _ _).map
        ((Functor.mapHomologicalComplexCompIso c' (ComplexShape.up ℤ)).inv.app K.obj.as) := by
  simp [Functor.mapHomotopyCategoryPlusCompIso]
  rfl

/-- The mate of a square on complexes up to homotopy. -/
theorem isIso_mateEquiv_mapHomotopyPlus [IsIso (mateEquiv adj adj' (squareOfIso c c')).natTrans]
    (K : HomotopyCategory.Plus B) : IsIso ((mateEquiv adj.mapHomotopyPlus adj'.mapHomotopyPlus
      (squareOfIso (Functor.mapHomotopyCategoryPlusCompIso c)
        (Functor.mapHomotopyCategoryPlusCompIso c'))).natTrans.app K) := by
  let X := R.mapHomotopyCategoryPlus.obj K
  let a₀ := ((Functor.mapHomologicalComplexCompIso c (.up ℤ)).hom.app X.obj.as ≫
    (Functor.mapHomologicalComplexCompIso c' (.up ℤ)).inv.app X.obj.as) ≫
      (H.mapHomologicalComplex (.up ℤ)).map (adj.mapComplexes.counit.app K.obj.as)
  let a := (squareOfIso (Functor.mapHomotopyCategoryPlusCompIso c)
      (Functor.mapHomotopyCategoryPlusCompIso c')).natTrans.app X ≫
        H.mapHomotopyCategoryPlus.map (adj.mapHomotopyPlus.counit.app K)
  have h : a.hom = (HomotopyCategory.quotient _ _).map a₀ := by
    refine Eq.trans ?_ (((HomotopyCategory.quotient _ _).map_comp _ _).trans
      (congrArg (· ≫ _) ((HomotopyCategory.quotient _ _).map_comp _ _))).symm
    exact congrArg₂ (fun x y ↦ (x ≫ y) ≫ _) (mapHomotopyCategoryPlusCompIso_hom_app_hom c X)
      (mapHomotopyCategoryPlusCompIso_inv_app_hom c' X)
  have h₁ := mapHomotopyPlus_homEquiv_hom adj' (K := G.mapHomotopyCategoryPlus.obj X)
    (L := H.mapHomotopyCategoryPlus.obj K) h
  let b : (G.mapHomotopyCategoryPlus.obj X).obj.as ⟶ (R'.mapHomologicalComplex _).obj
    (H.mapHomotopyCategoryPlus.obj K).obj.as := adj'.mapComplexes.homEquiv _ _ a₀
  have h₂ : IsIso b := by
    have (n : ℤ) : IsIso (b.f n) := by
      have h₂ : b.f n = (mateEquiv adj adj' (squareOfIso c c')).natTrans.app (K.obj.as.X n) :=
        (mateEquiv_app_eq_homEquiv adj adj' (squareOfIso c c') (d := K.obj.as.X n)).symm
      rw [h₂]
      exact NatIso.isIso_app_of_isIso _ _
    exact HomologicalComplex.Hom.isIso_of_components _
  have h₃ : IsIso ((HomotopyCategory.Plus.ι A').map ((mateEquiv adj.mapHomotopyPlus
      adj'.mapHomotopyPlus (squareOfIso (Functor.mapHomotopyCategoryPlusCompIso c)
        (Functor.mapHomotopyCategoryPlusCompIso c'))).natTrans.app K)) := by
    rw [mateEquiv_app_eq_homEquiv]
    have : IsIso ((HomotopyCategory.quotient A' _).map b) := inferInstance
    exact h₁ ▸ this
  exact isIso_of_reflects_iso _ (HomotopyCategory.Plus.ι A')

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A']
  [HasDerivedCategory B'] [EnoughInjectives B] [EnoughInjectives B'] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits H]
  [PreservesFiniteColimits H] [PreservesFiniteLimits M] [PreservesFiniteColimits M]

/-- The counit of the adjunction of derived functors. -/
theorem derivedPlus_counit_app (Y : DerivedCategory.Plus B) :
    adj.derivedPlus.counit.app Y = adj.derivedPlusCounit.app Y := by
  have h : adj.derivedPlus.counit.app Y =
    L.mapDerivedPlus.map (𝟙 _) ≫ adj.derivedPlusCounit.app Y := rfl
  rw [h, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The mate of the derived square on a complex up to homotopy. -/
theorem map_unit_comp_mateEquiv (K : HomotopyCategory.Plus B) :
    G.mapDerivedPlus.map (R.rightDerivedFunctorPlusUnit.app K) ≫
        (mateEquiv adj.derivedPlus adj'.derivedPlus
          (squareOfIso (derivedPlusCompIso c) (derivedPlusCompIso c'))).natTrans.app
            (Plus.Qh.obj K) ≫ R'.rightDerivedFunctorPlus.map (H.mapDerivedPlusFactors.hom.app K) =
      G.mapDerivedPlusFactors.hom.app _ ≫ Plus.Qh.map ((mateEquiv adj.mapHomotopyPlus
        adj'.mapHomotopyPlus (squareOfIso (Functor.mapHomotopyCategoryPlusCompIso c)
          (Functor.mapHomotopyCategoryPlusCompIso c'))).natTrans.app K) ≫
            R'.rightDerivedFunctorPlusUnit.app (H.mapHomotopyCategoryPlus.obj K) := by
  apply (adj'.derivedPlus.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  let X := R.mapHomotopyCategoryPlus.obj K
  have h₁ := map_rightDerivedFunctorPlusUnit_comp_derivedPlusCounit adj K
  have h₂ := map_rightDerivedFunctorPlusUnit_comp_derivedPlusCounit adj'
    (H.mapHomotopyCategoryPlus.obj K)
  rw [← derivedPlus_counit_app] at h₁ h₂
  have h₃ := mateEquiv_counit adj.derivedPlus adj'.derivedPlus
    (squareOfIso (derivedPlusCompIso c) (derivedPlusCompIso c')) (Plus.Qh.obj K)
  have h₄ := mateEquiv_counit adj.mapHomotopyPlus adj'.mapHomotopyPlus
    (squareOfIso (Functor.mapHomotopyCategoryPlusCompIso c)
      (Functor.mapHomotopyCategoryPlusCompIso c')) K
  have h₅ := derivedPlusCompIso_hom_app_Qh c X
  have h₆ := derivedPlusCompIso_hom_app_Qh c' X
  have h₇ := (squareOfIso (derivedPlusCompIso c) (derivedPlusCompIso c')).natTrans.naturality
    (R.rightDerivedFunctorPlusUnit.app K)
  have h₈ := adj'.derivedPlus.counit.naturality (H.mapDerivedPlusFactors.hom.app K)
  dsimp at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  simp only [Functor.map_comp, Category.assoc]
  have h₉ := L'.mapDerivedPlusFactors.hom.naturality ((mateEquiv adj.mapHomotopyPlus
    adj'.mapHomotopyPlus (squareOfIso (Functor.mapHomotopyCategoryPlusCompIso c)
      (Functor.mapHomotopyCategoryPlusCompIso c'))).natTrans.app K)
  have h₁₀ := H.mapDerivedPlusFactors.hom.naturality (adj.mapHomotopyPlus.counit.app K)
  have h₁₁ : (derivedPlusCompIso c').inv.app (Plus.Qh.obj X) ≫
      H.mapDerivedPlus.map (L.mapDerivedPlusFactors.hom.app X) ≫
        H.mapDerivedPlusFactors.hom.app (L.mapHomotopyCategoryPlus.obj X) =
      M.mapDerivedPlusFactors.hom.app X ≫
        Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso c').inv.app X) := by
    rw [← cancel_mono (Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso c').hom.app X))]
    have h₁₂ := congrArg Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso c').inv_hom_id_app X)
    rw [Functor.map_comp] at h₁₂
    simp only [Category.assoc]
    rw [h₁₂, ← h₆, Iso.inv_hom_id_app_assoc]
    exact ((congrArg _ (Plus.Qh.map_id _)).trans (Category.comp_id _)).symm
  dsimp at h₉ h₁₀
  rw [h₈, reassoc_of% h₃, h₂, reassoc_of% h₇, ← H.mapDerivedPlus.map_comp_assoc, h₁,
    Functor.map_comp_assoc, h₁₀, reassoc_of% h₁₁, reassoc_of% h₅, reassoc_of% h₉,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (L'.mapDerivedPlus.map _ ≫ L'.mapDerivedPlusFactors.hom.app _ ≫ ·)
    ((congrArg Plus.Qh.map (h₄.trans (Category.assoc _ _ _))).symm.trans (Plus.Qh.map_comp _ _))

/-- The mate of the derived square is an isomorphism, if the one of the square is so and the
functor `H` carries injective objects to acyclic ones. -/
theorem isIso_mateEquiv_derivedPlus [IsIso (mateEquiv adj adj' (squareOfIso c c')).natTrans]
    [PreservesFiniteLimits R'] {P : ObjectProperty B'} (hP : R'.IsAcyclicClass P)
    (hH : ∀ (I : B) [Injective I], P (H.obj I)) :
    IsIso (mateEquiv adj.derivedPlus adj'.derivedPlus
      (squareOfIso (derivedPlusCompIso c) (derivedPlusCompIso c'))).natTrans := by
  have (Y : DerivedCategory.Plus B) : IsIso ((mateEquiv adj.derivedPlus adj'.derivedPlus
      (squareOfIso (derivedPlusCompIso c) (derivedPlusCompIso c'))).natTrans.app Y) := by
    obtain ⟨N, ⟨i⟩⟩ := Functor.exists_injective_Qh_iso Y
    rw [← NatTrans.isIso_app_iff_of_iso _ i]
    let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj N
    let K := (HomotopyCategory.Plus.quotient B).obj I
    have h₁ : IsIso (R.rightDerivedFunctorPlusUnit.app K) := inferInstanceAs (IsIso (_))
    have h₂ : IsIso (R'.rightDerivedFunctorPlusUnit.app (H.mapHomotopyCategoryPlus.obj K)) :=
      hP.isIso_rightDerivedFunctorPlusUnit_app (H.mapCochainComplexPlus.obj I)
        (fun n ↦ @hH _ (N.obj.X n).property)
    have h₃ := isIso_mateEquiv_mapHomotopyPlus adj adj' c c' K
    have h₄ := map_unit_comp_mateEquiv adj adj' c c' K
    have h₅ : IsIso (G.mapDerivedPlus.map (R.rightDerivedFunctorPlusUnit.app K) ≫
        (mateEquiv adj.derivedPlus adj'.derivedPlus
          (squareOfIso (derivedPlusCompIso c) (derivedPlusCompIso c'))).natTrans.app
            (Plus.Qh.obj K) ≫ R'.rightDerivedFunctorPlus.map
              (H.mapDerivedPlusFactors.hom.app K)) := by
      rw [h₄]
      infer_instance
    rw [isIso_comp_left_iff, isIso_comp_right_iff] at h₅
    exact h₅
  exact NatIso.isIso_of_isIso_app _

end FurtherNotions.WebsterWilliamson
