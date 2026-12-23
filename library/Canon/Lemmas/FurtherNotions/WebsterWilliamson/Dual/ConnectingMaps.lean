import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedShift
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FourTermMap

/-!
# Exact functors and connecting maps

Exact functors `K` and `H`, compatible with two short exact sequences of exact functors, carry the
connecting maps of the first sequence to those of the second.

## Main results

* `FurtherNotions.WebsterWilliamson.map_connectingPlus`: connecting maps go to connecting maps on
  bounded below derived categories.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory A'] [HasDerivedCategory B']

section Square

variable {F : A ⥤ B} {K : B ⥤ B'} {H : A ⥤ A'} {F' : A' ⥤ B'} [F.Additive] [K.Additive]
  [H.Additive] [F'.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K] [PreservesFiniteLimits H]
  [PreservesFiniteColimits H] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (e : F ⋙ K ≅ H ⋙ F')

/-- Composites of two pairs of exact functors that are isomorphic give isomorphic composites on
derived categories. -/
def unboundedSquare :
    F.mapDerivedCategory ⋙ K.mapDerivedCategory ≅ H.mapDerivedCategory ⋙ F'.mapDerivedCategory :=
  derivedCompIso e ≪≫ H.mapDerivedComp F'

/-- The isomorphism of composites on the class of a complex. -/
theorem unboundedSquare_app_Q (C : CochainComplex A ℤ) :
    (unboundedSquare e).hom.app (Q.obj C) ≫
        F'.mapDerivedCategory.map (H.mapDerivedCategoryFactors.hom.app C) ≫
          F'.mapDerivedCategoryFactors.hom.app ((H.mapHomologicalComplex _).obj C) =
      K.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C) ≫
        K.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj C) ≫
          Q.map ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app C) := by
  have key {X Y Z W V U T : DerivedCategory B'} {p : X ⟶ Y} {q : Y ⟶ Z} {r : Z ⟶ W} (d : V ≅ W)
      (i : V ≅ U) {f : U ⟶ T} {g : T ⟶ W} (hi : i.inv ≫ d.hom = f ≫ g) :
      ((p ≫ q ≫ r ≫ d.inv) ≫ i.hom) ≫ f ≫ g = p ≫ q ≫ r := by
    simp [← hi]
  exact (congrArg (fun t ↦ (t ≫ _) ≫ _) (derivedCompIso_hom_app e C)).trans
    (key ((H ⋙ F').mapDerivedCategoryFactors.app C) ((H.mapDerivedComp F').app _)
      (mapDerivedComp_app_Q H F' C))

/-- The isomorphism of composites on bounded below derived categories is the one on derived
categories. -/
theorem ι_map_mapDerivedPlusSquare (X : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((Functor.mapDerivedPlusSquare F K H F' e).hom.app X) =
      (unboundedSquare e).hom.app X.obj := by
  have h : DerivedCategory.Plus.ι.map ((H.mapDerivedPlusComp F').hom.app X) =
      (H.mapDerivedComp F').hom.app X.obj :=
    ((TStructure.t (C := B')).plus.fullyFaithfulι.map_preimage _).trans (Category.comp_id _)
  exact (congrArg DerivedCategory.Plus.ι.map (Category.assoc _ _ _).symm).trans
    ((DerivedCategory.Plus.ι.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (ι_map_derivedPlusCompIso_hom_app e X) h))

end Square

section Sequence

variable {F₁ F₂ F₃ : A ⥤ B} {F₁' F₂' F₃' : A' ⥤ B'} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₃] [F₁'.Additive] [F₂'.Additive] [F₃'.Additive]
  [PreservesFiniteLimits F₁'] [PreservesFiniteColimits F₁'] [PreservesFiniteLimits F₃']
  [PreservesFiniteColimits F₃']
  {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃} (w : ∀ X, α.app X ≫ β.app X = 0)
  (h : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).ShortExact)
  {α' : F₁' ⟶ F₂'} {β' : F₂' ⟶ F₃'} (w' : ∀ X, α'.app X ≫ β'.app X = 0)
  (h' : ∀ X, (ShortComplex.mk (α'.app X) (β'.app X) (w' X)).ShortExact)
  {H : A ⥤ A'} {K : B ⥤ B'} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  (e₁ : F₁ ⋙ K ≅ H ⋙ F₁') (e₂ : F₂ ⋙ K ≅ H ⋙ F₂') (e₃ : F₃ ⋙ K ≅ H ⋙ F₃')
  (hα : ∀ X, K.map (α.app X) ≫ e₂.hom.app X = e₁.hom.app X ≫ α'.app (H.obj X))
  (hβ : ∀ X, K.map (β.app X) ≫ e₃.hom.app X = e₂.hom.app X ≫ β'.app (H.obj X))

/-- The connecting map on the class of a complex. -/
theorem connecting_app_Q (C : CochainComplex A ℤ) :
    (NatTrans.connecting α β w h).app (Q.obj C) ≫
        (F₁.mapDerivedCategoryFactors.hom.app C)⟦(1 : ℤ)⟧' =
      F₃.mapDerivedCategoryFactors.hom.app C ≫
        triangleOfSESδ (complexSequence_shortExact α β w h C) := by
  have key {X Y Z : DerivedCategory B} (i : Z ≅ Y) {T : _ ⥤ DerivedCategory B} {a : X ⟶ T.obj Y}
      {U : DerivedCategory B} {b : U ⟶ X} :
      (b ≫ (a ≫ T.map i.inv) ≫ 𝟙 _) ≫ T.map i.hom = b ≫ a := by
    simp [← Functor.map_comp]
  exact (congrArg (· ≫ _) (Localization.liftNatTrans_app ..)).trans
    (key (F₁.mapDerivedCategoryFactors.app C))

include hα hβ

/-- An exact functor takes connecting maps to connecting maps. -/
theorem map_connecting (X : DerivedCategory A) :
    K.mapDerivedCategory.map ((NatTrans.connecting α β w h).app X) ≫
        (K.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app _ ≫
          ((unboundedSquare e₁).hom.app X)⟦(1 : ℤ)⟧' =
      (unboundedSquare e₃).hom.app X ≫
        (NatTrans.connecting α' β' w' h').app (H.mapDerivedCategory.obj X) := by
  let L := Functor.whiskerRight (NatTrans.connecting α β w h) K.mapDerivedCategory ≫
    Functor.whiskerLeft F₁.mapDerivedCategory (K.mapDerivedCategory.commShiftIso (1 : ℤ)).hom ≫
      Functor.whiskerRight (unboundedSquare e₁).hom (shiftFunctor (DerivedCategory B') (1 : ℤ))
  let R := (unboundedSquare e₃).hom ≫
    Functor.whiskerLeft H.mapDerivedCategory (NatTrans.connecting α' β' w' h')
  suffices L = R from congr_app this X
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    fun C ↦ ?_
  let D := (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  let φ : (complexSequence α β w C).map (K.mapHomologicalComplex _) ⟶
      complexSequence α' β' w' D :=
    ShortComplex.homMk ((NatTrans.mapHomologicalComplex e₁.hom _).app C)
      ((NatTrans.mapHomologicalComplex e₂.hom _).app C)
      ((NatTrans.mapHomologicalComplex e₃.hom _).app C)
      (HomologicalComplex.hom_ext _ _ fun n ↦ (hα (C.X n)).symm)
      (HomologicalComplex.hom_ext _ _ fun n ↦ (hβ (C.X n)).symm)
  have hK : ((complexSequence α β w C).map
      (K.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ (h (C.X n)).map_of_exact K
  have h₁ := map_triangleOfSESδ (CochainComplex.mapsConnectingMaps_mapHomologicalComplex K)
    K.mapDerivedCategoryFactors.hom (complexSequence_shortExact α β w h C) hK
  have h₂ := triangleOfSESδ_naturality hK (complexSequence_shortExact α' β' w' h' D) φ
  have h₃ := (K.mapDerivedCategory.map_comp _ _).symm.trans ((congrArg K.mapDerivedCategory.map
    (connecting_app_Q w h C)).trans (K.mapDerivedCategory.map_comp _ _))
  have h₄ := connecting_app_Q w' h' D
  have h₅ := (NatTrans.connecting α' β' w' h').naturality (H.mapDerivedCategoryFactors.hom.app C)
  have h₆ := (K.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.naturality
    (F₁.mapDerivedCategoryFactors.hom.app C)
  have key {P₃ R₃ U₃ V₃ N₃ M₃ P₁ R₁ U₁ V₁ N₁ M₁ P N : DerivedCategory B'}
      {T : _ ⥤ DerivedCategory B'} {c : P₃ ⟶ P} {q : P ⟶ T.obj P₁} {s₁ : P₁ ⟶ R₁} {s₃ : P₃ ⟶ R₃}
      {c' : R₃ ⟶ T.obj R₁} {g₁ : R₁ ⟶ U₁} {i₁ : U₁ ⟶ V₁} {g₃ : R₃ ⟶ U₃} {i₃ : U₃ ⟶ V₃}
      {a₁ : P₁ ⟶ N₁} {b₁ : N₁ ⟶ M₁} {d₁ : M₁ ⟶ V₁} {a₃ : P₃ ⟶ N₃} {b₃ : N₃ ⟶ M₃} {d₃ : M₃ ⟶ V₃}
      {a : P ⟶ N} {q' : N ⟶ T.obj N₁} {t : N₃ ⟶ N} {t' : M₃ ⟶ T.obj M₁} {u : V₃ ⟶ T.obj V₁}
      {c'' : U₃ ⟶ T.obj U₁} (hg : IsIso g₁) (hi : IsIso i₁)
      (k₁ : s₁ ≫ g₁ ≫ i₁ = a₁ ≫ b₁ ≫ d₁) (k₃ : s₃ ≫ g₃ ≫ i₃ = a₃ ≫ b₃ ≫ d₃)
      (h₁ : t ≫ q' ≫ T.map b₁ = b₃ ≫ t') (h₂ : t' ≫ T.map d₁ = d₃ ≫ u) (h₃ : c ≫ a = a₃ ≫ t)
      (h₄ : c'' ≫ T.map i₁ = i₃ ≫ u) (h₅ : g₃ ≫ c'' = c' ≫ T.map g₁)
      (h₆ : a ≫ q' = q ≫ T.map a₁) : c ≫ q ≫ T.map s₁ = s₃ ≫ c' := by
    have k₁ := congrArg T.map k₁
    simp only [Functor.map_comp] at k₁
    rw [← cancel_mono (T.map g₁), ← cancel_mono (T.map i₁)]
    simp only [Category.assoc]
    rw [k₁, ← reassoc_of% h₅, h₄, ← reassoc_of% h₆, reassoc_of% h₃, reassoc_of% h₁, h₂,
      reassoc_of% k₃]
  exact key inferInstance inferInstance (unboundedSquare_app_Q e₁ C) (unboundedSquare_app_Q e₃ C)
    h₁ h₂ h₃ h₄ h₅ h₆

/-- An exact functor takes connecting maps of bounded below objects to connecting maps. -/
theorem map_connectingPlus (X : DerivedCategory.Plus A) :
    K.mapDerivedPlus.map ((NatTrans.connectingPlus α β w h).app X) ≫
        (K.mapDerivedPlus.commShiftIso (1 : ℤ)).hom.app _ ≫
          ((Functor.mapDerivedPlusSquare _ _ _ _ e₁).hom.app X)⟦(1 : ℤ)⟧' =
      (Functor.mapDerivedPlusSquare _ _ _ _ e₃).hom.app X ≫
        (NatTrans.connectingPlus α' β' w' h').app (H.mapDerivedPlus.obj X) := by
  have h₁ : DerivedCategory.Plus.ι.map ((NatTrans.connectingPlus α β w h).app X) =
      (NatTrans.connecting α β w h).app X.obj ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app (F₁.mapDerivedPlus.obj X) :=
    (TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _
  have h₂ : DerivedCategory.Plus.ι.map
      ((NatTrans.connectingPlus α' β' w' h').app (H.mapDerivedPlus.obj X)) =
      (NatTrans.connecting α' β' w' h').app (H.mapDerivedCategory.obj X.obj) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
          (F₁'.mapDerivedPlus.obj (H.mapDerivedPlus.obj X)) :=
    (TStructure.t (C := B')).plus.fullyFaithfulι.map_preimage _
  refine DerivedCategory.Plus.ι.map_injective ?_
  have h₃ := map_connecting w h w' h' e₁ e₂ e₃ hα hβ X.obj
  have h₄ := ι_map_mapDerivedPlusSquare e₁ X
  have h₅ := ι_map_mapDerivedPlusSquare e₃ X
  have h₆ := NatTrans.shift_app_comm (mapDerivedPlusι K).hom (1 : ℤ) (F₁.mapDerivedPlus.obj X)
  have h₇ := (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.naturality
    ((Functor.mapDerivedPlusSquare _ _ _ _ e₁).hom.app X)
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h₆
  have key {P M N Y Z R Y' Z' : DerivedCategory B'} (m : M ≅ N) (z : Z ≅ Z') {y : Y ⟶ Y'}
      {a : P ⟶ M} {b : M ⟶ Y} {d : Y ⟶ Z} {t s₃ : P ⟶ R} {e : R ⟶ Z} {c : P ⟶ N} {q : N ⟶ Y'}
      {s₁ : Y' ⟶ Z'} {c' : R ⟶ Z'} {i : Y' ⟶ Y'} {j : M ⟶ M} (hi : i = 𝟙 Y') (hj : j = 𝟙 M)
      (h₁ : a = c ≫ m.inv) (h₂ : e = c' ≫ z.inv) (h₃ : c ≫ q ≫ s₁ = s₃ ≫ c') (h₅ : t = s₃)
      (h₆ : (b ≫ y) ≫ i = j ≫ m.hom ≫ q) (h₇ : d ≫ z.hom = y ≫ s₁) :
      a ≫ b ≫ d = t ≫ e := by
    rw [hi, hj, Category.comp_id, Category.id_comp] at h₆
    rw [← cancel_mono z.hom, h₂, h₁, h₅]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h₇, reassoc_of% h₆, Iso.inv_hom_id_assoc, h₃]
  refine (DerivedCategory.Plus.ι.map_comp _ _).trans ?_
  refine ((congrArg (_ ≫ ·) (DerivedCategory.Plus.ι.map_comp _ _))).trans ?_
  refine Eq.trans ?_ (DerivedCategory.Plus.ι.map_comp _ _).symm
  exact key (K.mapDerivedCategory.mapIso ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).app _))
    ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).app _)
    ((shiftFunctor (DerivedCategory B') (1 : ℤ)).map_id _) rfl
    ((congrArg K.mapDerivedCategory.map h₁).trans (K.mapDerivedCategory.map_comp _ _)) h₂ h₃ h₅ h₆
    (h₇.trans (congrArg (fun t ↦ _ ≫ (shiftFunctor _ (1 : ℤ)).map t) h₄))

end Sequence

end FurtherNotions.WebsterWilliamson
