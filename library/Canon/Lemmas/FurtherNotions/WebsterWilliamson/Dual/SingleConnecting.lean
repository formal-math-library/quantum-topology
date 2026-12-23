import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleConnecting
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SingleMaps
import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinExt

/-!
# Connecting maps at objects in one degree

The connecting map of a short exact sequence of functors at an object in one degree is the class of
the exact sequence of its values. For two sequences this is the class of an exact sequence of four
terms.

## Main results

* `FurtherNotions.WebsterWilliamson.connectingPlus_app_single`: one sequence.
* `FurtherNotions.WebsterWilliamson.doubleConnecting_app_shift`,
  `FurtherNotions.WebsterWilliamson.doubleConnecting_comp_shiftIso`: two sequences.
-/

open CategoryTheory Limits DerivedCategory Abelian
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B]

/-- The connecting map of a short exact sequence of objects in degree zero. -/
theorem singleδ_eq {S : ShortComplex B} (hS : S.ShortExact) : hS.singleδ =
    triangleOfSESδ (hS.map_of_exact (HomologicalComplex.single B (ComplexShape.up ℤ) 0)) := by
  have h₁ : ((SingleFunctors.evaluation _ _ 0).mapIso (singleFunctorsPostcompQIso B)).hom.app S.X₃ =
    𝟙 _ := congr(($(singleFunctorsPostcompQIso_hom_hom B 0)).app S.X₃)
  have h₂ : ((SingleFunctors.evaluation _ _ 0).mapIso (singleFunctorsPostcompQIso B)).inv.app S.X₁ =
    𝟙 _ := congr(($(singleFunctorsPostcompQIso_inv_hom B 0)).app S.X₁)
  exact (congrArg₂ (fun a b ↦ a ≫ triangleOfSESδ (hS.map_of_exact
    (HomologicalComplex.single B (ComplexShape.up ℤ) 0)) ≫ b⟦(1 : ℤ)⟧' ) h₁ h₂).trans
      ((Category.id_comp _).trans ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.comp_id _)))

variable {F₁ F₂ F₃ : A ⥤ B} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₃] {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃} (w : ∀ X, α.app X ≫ β.app X = 0)
  (h : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).ShortExact) (M : A)

/-- The connecting map at an object in degree zero, in the derived category. -/
theorem connecting_app_single : (NatTrans.connecting α β w h).app ((singleFunctor A 0).obj M) ≫
    (F₁.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single A (.up ℤ) 0).obj M) ≫
      Q.map (singleComplexIso F₁ M).hom)⟦(1 : ℤ)⟧' =
    (F₃.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single A (.up ℤ) 0).obj M) ≫
      Q.map (singleComplexIso F₃ M).hom) ≫ (h M).singleδ := by
  let C := (HomologicalComplex.single A (.up ℤ) 0).obj M
  let φ : complexSequence α β w C ⟶ (ShortComplex.mk (α.app M) (β.app M) (w M)).map
      (HomologicalComplex.single B (.up ℤ) 0) :=
    ShortComplex.homMk (singleComplexIso F₁ M).hom (singleComplexIso F₂ M).hom
      (singleComplexIso F₃ M).hom (map_comp_singleComplexIso M α).symm
        (map_comp_singleComplexIso M β).symm
  have h₂ := triangleOfSESδ_naturality (complexSequence_shortExact α β w h C)
    ((h M).map_of_exact (HomologicalComplex.single B (ComplexShape.up ℤ) 0)) φ
  rw [singleδ_eq]
  refine (congrArg (_ ≫ ·) ((shiftFunctor (DerivedCategory B) (1 : ℤ)).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (connecting_app_Q w h C)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- The connecting map of short exact sequences of functors at an object in degree zero is the class
of the exact sequence of its values. -/
theorem connectingPlus_app_single [HasExt.{w} B] :
    (NatTrans.connectingPlus α β w h).app ((Plus.singleFunctor A 0).obj M) ≫
        ((singlePlusIso F₁).hom.app M)⟦(1 : ℤ)⟧' =
      (singlePlusIso F₃).hom.app M ≫ extPlus (h M).extClass := by
  refine (bijective_map_shiftedHom Plus.ι).1 ?_
  let N := (Plus.singleFunctor A 0).obj M
  have h₁ : ShiftedHom.map ((NatTrans.connectingPlus α β w h).app N) Plus.ι =
      (NatTrans.connecting α β w h).app N.obj := by
    have e : Plus.ι.map ((NatTrans.connectingPlus α β w h).app N) = _ :=
      (TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _
    exact (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
      ((congrArg ((NatTrans.connecting α β w h).app N.obj ≫ ·)
        ((Plus.ι.commShiftIso (1 : ℤ)).inv_hom_id_app _)).trans (Category.comp_id _)))
  refine (map_comp_shift _ Plus.ι _).trans (Eq.trans ?_ (map_precomp _ Plus.ι _).symm)
  rw [map_extPlus, h₁, (h M).extClass_hom, ι_map_singlePlusIso, ι_map_singlePlusIso]
  exact connecting_app_single w h M

section Double

variable {G₁ G₂ G₃ : A ⥤ B} [G₁.Additive] [G₂.Additive] [G₃.Additive] [PreservesFiniteLimits G₁]
  [PreservesFiniteColimits G₁] [PreservesFiniteLimits G₃] [PreservesFiniteColimits G₃]
  (D : DoubleSequence F₁ F₂ F₃ G₁ G₂ G₃) [HasExt.{w} B] {R K : B} (E : TwoExtension R K)
  [IsIso ((NatTrans.mapDerivedPlus D.γ).app ((Plus.singleFunctor A 0).obj M))]
  {v₀ : F₁.obj M ⟶ E.Q} {v : F₂.obj M ⟶ E.B} {r : F₃.obj M ⟶ R} {κ : G₁.obj M ⟶ K}
  {u : G₂.obj M ⟶ E.A} (hv : D.α.app M ≫ v = v₀ ≫ E.j) (hr : v ≫ E.q = D.β.app M ≫ r)
  (hu : D.α'.app M ≫ u = κ ≫ E.i) (hp : u ≫ E.p = D.β'.app M ≫ D.γ.app M ≫ v₀)

include hv hr hu hp

/-- The composite of the connecting maps at an object in degree zero. -/
theorem doubleConnecting_app_single :
    doubleConnecting D ((Plus.singleFunctor A 0).obj M) ≫
        ((singlePlusIso G₁).hom.app M ≫ (Plus.singleFunctor B 0).map κ)⟦(2 : ℤ)⟧' =
      (singlePlusIso F₃).hom.app M ≫ (Plus.singleFunctor B 0).map r ≫ extPlus E.extClass := by
  let S := Plus.singleFunctor B 0
  let N := (Plus.singleFunctor A 0).obj M
  have h₁ := connectingPlus_app_single D.w D.h M
  have h₂ := connectingPlus_app_single D.w' D.h' M
  have h₃ := ShortComplex.ShortExact.extClass_naturality (D.h M) E.shortExact_right
    ⟨v₀, v, r, hv.symm, hr⟩
  have h₄ := ShortComplex.ShortExact.extClass_naturality (D.h' M) E.shortExact_left
    ⟨κ, u, D.γ.app M ≫ v₀, hu.symm, hp⟩
  have h₅ := mapDerivedPlus_app_comp_singlePlusIso M D.γ
  have k₁ {P Q Q' : B} (x : Ext P Q 1) (f : Q ⟶ Q') :
      extPlus (x.comp (Ext.mk₀ f) (add_zero 1)) = extPlus x ≫ (S.map f)⟦(1 : ℤ)⟧' := by
    rw [extPlus_comp, extPlus_mk₀]
    exact ShiftedHom.comp_mk₀ _ _ _ _
  have k₂ {P' P Q : B} (x : Ext P Q 1) (f : P' ⟶ P) :
      extPlus ((Ext.mk₀ f).comp x (zero_add 1)) = S.map f ≫ extPlus x := by
    rw [extPlus_comp, extPlus_mk₀]
    exact ShiftedHom.mk₀_comp _ _ _ _
  have h₆ := (k₁ _ _).symm.trans ((congrArg extPlus h₃).trans (k₂ _ _))
  have h₇ := (k₁ _ _).symm.trans ((congrArg extPlus h₄).trans (k₂ _ _))
  have key {T U : Plus B ⥤ Plus B} (e : T ⋙ T ⟶ U) {P₁ P₃ G₁ G₃ S₁ S₃ R₁ R₃ Q K R : Plus B}
      {c : P₃ ⟶ T.obj P₁} {g : G₃ ⟶ P₁} [IsIso g] {c' : G₃ ⟶ T.obj G₁} {s₁ : P₁ ⟶ S₁} {s₃ : P₃ ⟶ S₃}
      {t₁ : G₁ ⟶ R₁} {t₃ : G₃ ⟶ R₃} {x : S₃ ⟶ T.obj S₁} {x' : R₃ ⟶ T.obj R₁} {v : S₁ ⟶ Q}
      {k : R₁ ⟶ K} {r : S₃ ⟶ R} {y : R ⟶ T.obj Q} {y' : Q ⟶ T.obj K} {γ : R₃ ⟶ S₁} {γ' : R₃ ⟶ Q}
      (hγ : γ' = γ ≫ v) (h₁ : c ≫ T.map s₁ = s₃ ≫ x) (h₂ : c' ≫ T.map t₁ = t₃ ≫ x')
      (h₅ : g ≫ s₁ = t₃ ≫ γ) (h₆ : x ≫ T.map v = r ≫ y) (h₇ : x' ≫ T.map k = γ' ≫ y') :
      (c ≫ T.map (inv g ≫ c') ≫ e.app _) ≫ U.map (t₁ ≫ k) = s₃ ≫ r ≫ y ≫ T.map y' ≫ e.app _ := by
    have h₈ : c' ≫ T.map (t₁ ≫ k) = g ≫ s₁ ≫ v ≫ y' := by
      rw [T.map_comp, reassoc_of% h₂, h₇, hγ, reassoc_of% h₅, Category.assoc]
    have h₉ := e.naturality (t₁ ≫ k)
    rw [Category.assoc, Category.assoc, ← h₉, Functor.comp_map, ← T.map_comp_assoc, Category.assoc,
      h₈, IsIso.inv_hom_id_assoc, T.map_comp, T.map_comp, Category.assoc, Category.assoc,
      reassoc_of% h₁, reassoc_of% h₆]
  have h₈ : extPlus E.extClass = extPlus E.shortExact_right.extClass ≫
      (extPlus E.shortExact_left.extClass)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).inv.app _ := extPlus_comp _ _ rfl
  rw [h₈]
  exact key (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).inv (S.map_comp _ _) h₁ h₂ h₅ h₆ h₇

/-- The composite of the connecting maps at an object in one degree. -/
theorem doubleConnecting_app_shift {n n' : ℤ} (hn : n + 2 = n')
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app (((Plus.singleFunctor A 0).obj M)⟦n⟧))] :
    doubleConnecting D (((Plus.singleFunctor A 0).obj M)⟦n⟧) ≫
        ((shiftSingleIso G₁ n M).hom ≫ ((Plus.singleFunctor B 0).map κ)⟦n⟧' )⟦(2 : ℤ)⟧' ≫
          (shiftFunctorAdd' _ n 2 n' hn).inv.app _ =
      (shiftSingleIso F₃ n M).hom ≫ ((Plus.singleFunctor B 0).map r)⟦n⟧' ≫
        extShift E.extClass hn := by
  have h₁ := doubleConnecting_shift D ((Plus.singleFunctor A 0).obj M) n
  have h₂ := doubleConnecting_app_single M D E hv hr hu hp
  have h₃ (Y : Plus B) : (shiftComm Y 2 n).hom ≫ (shiftFunctorAdd' _ n 2 n' hn).inv.app Y =
      (shiftFunctorAdd' _ 2 n n' (by rw [add_comm, hn])).inv.app Y := by
    have h := congr(($(shiftFunctorComm_eq (Plus B) 2 n n' (by rw [add_comm, hn]))).hom.app Y)
    exact (congrArg (· ≫ _) h).trans (by simp)
  have key {T T' U : Plus B ⥤ Plus B} {a : T' ⋙ T ⟶ U} {a' : T ⋙ T' ⟶ U} {c : T' ⋙ T ⟶ T ⋙ T'}
      (hc : ∀ Y, c.app Y ≫ a'.app Y = a.app Y) {P₁ P₃ Q₁ Q₃ G K R S : Plus B} {d : P₃ ⟶ T'.obj P₁}
      {dₙ : Q₃ ⟶ T'.obj Q₁} {s₁ : Q₁ ⟶ T.obj P₁} {s₃ : Q₃ ⟶ T.obj P₃} {t₁ : P₁ ⟶ G} {k : G ⟶ K}
      {t₃ : P₃ ⟶ S} {r : S ⟶ R} {e : R ⟶ T'.obj K}
      (h₁ : dₙ ≫ T'.map s₁ = s₃ ≫ T.map d ≫ c.app P₁) (h₂ : d ≫ T'.map (t₁ ≫ k) = t₃ ≫ r ≫ e) :
      dₙ ≫ T'.map ((s₁ ≫ T.map t₁) ≫ T.map k) ≫ a'.app K =
        (s₃ ≫ T.map t₃) ≫ T.map r ≫ T.map e ≫ a.app K := by
    have h₄ := c.naturality (t₁ ≫ k)
    have h₅ := congrArg T.map h₂
    simp only [Functor.map_comp, Functor.comp_map, Category.assoc] at h₁ h₂ h₄ h₅ ⊢
    rw [reassoc_of% h₁, ← reassoc_of% h₄, hc, reassoc_of% h₅]
  exact key (c := (shiftFunctorComm (Plus B) 2 n).hom) h₃ h₁ h₂

end Double

/-- Let the quotient of the first sequence be the identity. Then the composite of the connecting
maps at an object in one degree is the class of an exact sequence of four terms. -/
theorem doubleConnecting_comp_shiftIso {F₁ F₂ F₃ G₁ G₂ G₃ W : A ⥤ A} [F₁.Additive] [F₂.Additive]
    [F₃.Additive] [G₁.Additive] [G₂.Additive] [G₃.Additive] [W.Additive] [PreservesFiniteLimits F₁]
    [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁] [PreservesFiniteLimits G₃]
    [PreservesFiniteColimits G₃] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    [HasExt.{w} A] (D : DoubleSequence F₁ F₂ F₃ G₁ G₂ G₃) (e : F₃ ≅ 𝟭 A) (t : G₁ ⟶ W) {M K : A}
    (c : W.obj M ≅ K) (E : TwoExtension M K) {n n' : ℤ} (hn : n + 2 = n')
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app ((Plus.singleFunctor A 0).obj M))]
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app (((Plus.singleFunctor A 0).obj M)⟦n⟧))]
    {v₀ : F₁.obj M ⟶ E.Q} {v : F₂.obj M ⟶ E.B} {u : G₂.obj M ⟶ E.A}
    (hv : D.α.app M ≫ v = v₀ ≫ E.j) (hr : v ≫ E.q = D.β.app M ≫ e.hom.app M)
    (hu : D.α'.app M ≫ u = (t.app M ≫ c.hom) ≫ E.i)
    (hp : u ≫ E.p = D.β'.app M ≫ D.γ.app M ≫ v₀) :
    ((NatIso.mapDerivedPlus e ≪≫ Functor.mapDerivedPlusId A).inv.app _ ≫
        doubleConnecting D (((Plus.singleFunctor A 0).obj M)⟦n⟧) ≫
          ((NatTrans.mapDerivedPlus t).app _)⟦(2 : ℤ)⟧' ) ≫
      ((shiftFunctor _ (2 : ℤ)).mapIso (shiftIso W n c) ≪≫
        (shiftFunctorAdd' _ n 2 n' hn).symm.app _).hom = extShift E.extClass hn := by
  have h₁ := doubleConnecting_app_shift M D E hv hr hu hp hn
  have h₂ := mapDerivedPlus_app_comp_shiftSingleIso n M t
  have h₃ := mapDerivedPlus_app_comp_shiftSingleIso n M e.hom
  have h₄ := (Plus.singleFunctor A 0 ⋙ shiftFunctor _ n).map_comp (t.app M) c.hom
  rw [← mapDerivedPlusId_app_shift_single] at h₃
  have key {T : Plus A ⥤ Plus A} {N N' P P' X₁ X₂ X₃ Y Z : Plus A} (i : N' ≅ N)
      {d : N' ⟶ T.obj P} {m : P ⟶ P'} {s₁ : P ⟶ X₁} {s₂ : P' ⟶ X₂} {s₃ : N' ⟶ X₃} {r : X₃ ⟶ N}
      {κ : X₁ ⟶ Y} {κ₁ : X₁ ⟶ X₂} {κ₂ : X₂ ⟶ Y} {w : T.obj Y ⟶ Z} {x : N ⟶ Z}
      (h₁ : d ≫ T.map (s₁ ≫ κ) ≫ w = s₃ ≫ r ≫ x) (h₂ : m ≫ s₂ = s₁ ≫ κ₁) (h₃ : i.hom = s₃ ≫ r)
      (h₄ : κ = κ₁ ≫ κ₂) : (i.inv ≫ d ≫ T.map m) ≫ T.map (s₂ ≫ κ₂) ≫ w = x := by
    have h₅ : m ≫ s₂ ≫ κ₂ = s₁ ≫ κ := by rw [reassoc_of% h₂, h₄]
    rw [Category.assoc, Category.assoc, ← T.map_comp_assoc, h₅, h₁, ← reassoc_of% h₃,
      i.inv_hom_id_assoc]
  exact key ((NatIso.mapDerivedPlus e ≪≫ Functor.mapDerivedPlusId A).app _) h₁ h₂ h₃ h₄

end FurtherNotions.WebsterWilliamson
