import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ShiftClass
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConnectingMaps

/-!
# Connecting maps of shifted complexes

The connecting map of a short exact sequence of exact functors on a complex shifted by `n` is the
shifted connecting map, up to the sign `(-1) ^ n`.

## Main results

* `FurtherNotions.WebsterWilliamson.connectingPlus_shift`: the connecting map of a shifted bounded below
  complex.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F₁ F₂ F₃ : A ⥤ B} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₃] {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃} (w : ∀ X, α.app X ≫ β.app X = 0)
  (h : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).ShortExact)

/-- The connecting map of a shifted complex, up to a sign. -/
theorem connecting_shift (X : DerivedCategory A) (n : ℤ) :
    (NatTrans.connecting α β w h).app (X⟦n⟧) ≫
        ((F₁.mapDerivedCategory.commShiftIso n).hom.app X)⟦(1 : ℤ)⟧' =
      n.negOnePow • ((F₃.mapDerivedCategory.commShiftIso n).hom.app X ≫
        ((NatTrans.connecting α β w h).app X)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory B) (1 : ℤ) n).hom.app _) := by
  let L := Functor.whiskerLeft (shiftFunctor (DerivedCategory A) n)
      (NatTrans.connecting α β w h) ≫
    Functor.whiskerRight (F₁.mapDerivedCategory.commShiftIso n).hom
      (shiftFunctor (DerivedCategory B) (1 : ℤ))
  let R := n.negOnePow • ((F₃.mapDerivedCategory.commShiftIso n).hom ≫
    Functor.whiskerRight (NatTrans.connecting α β w h) (shiftFunctor (DerivedCategory B) n) ≫
      Functor.whiskerLeft F₁.mapDerivedCategory
        (shiftFunctorComm (DerivedCategory B) (1 : ℤ) n).hom)
  suffices L = R from congr_app this X
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    fun C ↦ ?_
  let φ : complexSequence α β w (C⟦n⟧) ⟶
      (complexSequence α β w C).map (shiftFunctor (CochainComplex B ℤ) n) :=
    ShortComplex.homMk (((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app C)
      (((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app C)
      (((F₃.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app C)
      (HomologicalComplex.hom_ext _ _ fun i ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
      (HomologicalComplex.hom_ext _ _ fun i ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
  have hn : ((complexSequence α β w C).map (shiftFunctor (CochainComplex B ℤ) n)).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ h (C.X (i + n))
  have h₁ := triangleOfSESδ_naturality (complexSequence_shortExact α β w h (C⟦n⟧)) hn φ
  have h₂ := triangleOfSESδ_shift (complexSequence_shortExact α β w h C) n hn
  have h₃ := connecting_app_Q w h C
  have h₄ := connecting_app_Q w h (C⟦n⟧)
  have h₅ := (NatTrans.connecting α β w h).naturality ((Q.commShiftIso n).hom.app C)
  have h₆ := NatTrans.shift_app_comm F₁.mapDerivedCategoryFactors.hom n C
  have h₇ := NatTrans.shift_app_comm F₃.mapDerivedCategoryFactors.hom n C
  have h₈ := (shiftFunctorComm (DerivedCategory B) (1 : ℤ) n).hom.naturality
    (F₁.mapDerivedCategoryFactors.hom.app C)
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h₆ h₇
  have key {T N : DerivedCategory B ⥤ DerivedCategory B} {P₁ P₃ P₁' P₃' M₁ M₃ U₁ U₃ V₁ V₃ W₁ W₃ :
      DerivedCategory B} {q₁ : P₁ ⟶ P₁'} {q₃ : P₃ ⟶ P₃'} {a : P₃' ⟶ T.obj P₁'} {a' : P₃ ⟶ T.obj P₁}
      {c₁ : P₁' ⟶ N.obj M₁} {c₃ : P₃' ⟶ N.obj M₃} {b : M₃ ⟶ T.obj M₁} {φ₁ : M₁ ⟶ U₁} {φ₃ : M₃ ⟶ U₃}
      {φ₁' : P₁ ⟶ V₁} {φ₃' : P₃ ⟶ V₃} {f₁ : V₁ ⟶ W₁} {f₃ : V₃ ⟶ W₃} (r₁ : W₁ ≅ N.obj U₁)
      {r₃ : W₃ ⟶ N.obj U₃} {d : U₃ ⟶ T.obj U₁} {d' : V₃ ⟶ T.obj V₁} {e : W₃ ⟶ T.obj W₁}
      {s : N.obj (T.obj M₁) ⟶ T.obj (N.obj M₁)} {s' : N.obj (T.obj U₁) ⟶ T.obj (N.obj U₁)}
      {ε : ℤˣ} (hq : IsIso q₃) (hφ : IsIso φ₁) (h₁ : d' ≫ T.map f₁ = f₃ ≫ e)
      (h₂ : e = ε • (r₃ ≫ N.map d ≫ s' ≫ T.map r₁.inv)) (h₃ : b ≫ T.map φ₁ = φ₃ ≫ d)
      (h₄ : a' ≫ T.map φ₁' = φ₃' ≫ d') (h₅ : q₃ ≫ a = a' ≫ T.map q₁)
      (h₆ : (q₁ ≫ c₁) ≫ N.map φ₁ = φ₁' ≫ f₁ ≫ r₁.hom) (h₇ : (q₃ ≫ c₃) ≫ N.map φ₃ = φ₃' ≫ f₃ ≫ r₃)
      (h₈ : N.map (T.map φ₁) ≫ s' = s ≫ T.map (N.map φ₁)) :
      a ≫ T.map c₁ = ε • (c₃ ≫ N.map b ≫ s) := by
    have h₃ := congrArg N.map h₃
    have h₆ := congrArg T.map h₆
    simp only [Functor.map_comp, Category.assoc] at h₃ h₆ h₇
    rw [← cancel_epi q₃, ← cancel_mono (T.map (N.map φ₁)), reassoc_of% h₅]
    simp only [Category.assoc]
    rw [h₆, reassoc_of% h₄, reassoc_of% h₁, h₂]
    simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
    rw [← h₈, reassoc_of% h₃, reassoc_of% h₇, ← Functor.map_comp, Iso.inv_hom_id]
    simp
  exact key ((Q.commShiftIso n).app _) inferInstance (F₁.mapDerivedCategoryFactors.app C).isIso_hom
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

/-- The connecting map of a shifted bounded below object, up to a sign. -/
theorem connectingPlus_shift (X : DerivedCategory.Plus A) (n : ℤ) :
    (NatTrans.connectingPlus α β w h).app (X⟦n⟧) ≫
        ((F₁.mapDerivedPlus.commShiftIso n).hom.app X)⟦(1 : ℤ)⟧' =
      n.negOnePow • ((F₃.mapDerivedPlus.commShiftIso n).hom.app X ≫
        ((NatTrans.connectingPlus α β w h).app X)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory.Plus B) (1 : ℤ) n).hom.app _) := by
  have h₀ (Y : DerivedCategory.Plus A) :
      DerivedCategory.Plus.ι.map ((NatTrans.connectingPlus α β w h).app Y) =
        (NatTrans.connecting α β w h).app Y.obj ≫
          (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app (F₁.mapDerivedPlus.obj Y) :=
    (TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _
  refine DerivedCategory.Plus.ι.map_injective ?_
  have h₁ := connecting_shift w h X.obj n
  have h₂ := (NatTrans.connecting α β w h).naturality
    ((DerivedCategory.Plus.ι.commShiftIso n).hom.app X)
  have h₃ := NatTrans.shift_app_comm (mapDerivedPlusι F₁).hom n X
  have h₄ := NatTrans.shift_app_comm (mapDerivedPlusι F₃).hom n X
  have h₅ := (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.naturality
    ((F₁.mapDerivedPlus.commShiftIso n).hom.app X)
  have h₆ := (DerivedCategory.Plus.ι.commShiftIso n).hom.naturality
    ((NatTrans.connectingPlus α β w h).app X)
  have h₇ := Functor.map_shiftFunctorComm DerivedCategory.Plus.ι (F₁.mapDerivedPlus.obj X)
    (1 : ℤ) n
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h₃ h₄
  have key {T N : DerivedCategory B ⥤ DerivedCategory B} {P₁ P₃ Z Z' Y₁ Y₃ M₁ M₃ R₁ R₃ S S' :
      DerivedCategory B} (z : Z ≅ T.obj P₁) (z' : Z' ≅ T.obj Y₁) (y : Y₁ ≅ N.obj M₁)
      {y₃ : Y₃ ⟶ N.obj M₃} {σ : S ⟶ N.obj S'} (σ' : S' ≅ T.obj M₁) {a' : P₃ ⟶ T.obj P₁} {m : P₃ ⟶ Z}
      {t : Z ⟶ Z'} {d₁ : P₁ ⟶ Y₁} {d₃ : P₃ ⟶ Y₃} {q₁ : P₁ ⟶ R₁} {q₃ : P₃ ⟶ R₃} {a : R₃ ⟶ T.obj R₁}
      {c₁ : R₁ ⟶ N.obj M₁} {c₃ : R₃ ⟶ N.obj M₃} {b : M₃ ⟶ T.obj M₁} {k : M₃ ⟶ S'} {u : Y₃ ⟶ S}
      {v : S ⟶ Z'} {s : N.obj (T.obj M₁) ⟶ T.obj (N.obj M₁)} {ε : ℤˣ} (hm : m = a' ≫ z.inv)
      (hk : k = b ≫ σ'.inv) (h₁ : a ≫ T.map c₁ = ε • (c₃ ≫ N.map b ≫ s))
      (h₂ : q₃ ≫ a = a' ≫ T.map q₁) (h₃ : (d₁ ≫ y.hom) ≫ N.map (𝟙 M₁) = 𝟙 P₁ ≫ q₁ ≫ c₁)
      (h₄ : (d₃ ≫ y₃) ≫ N.map (𝟙 M₃) = 𝟙 P₃ ≫ q₃ ≫ c₃) (h₅ : t ≫ z'.hom = z.hom ≫ T.map d₁)
      (h₆ : u ≫ σ = y₃ ≫ N.map k)
      (h₇ : v = σ ≫ N.map σ'.hom ≫ s ≫ T.map y.inv ≫ z'.inv) :
      m ≫ t = ε • (d₃ ≫ u ≫ v) := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h₃ h₄
    have h₃ := congrArg T.map h₃
    rw [Functor.map_comp, Functor.map_comp] at h₃
    rw [← cancel_mono z'.hom, ← cancel_mono (T.map y.hom), hm, h₇]
    simp only [Category.assoc]
    rw [reassoc_of% h₅, z.inv_hom_id_assoc, h₃, ← reassoc_of% h₂, h₁]
    simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← T.map_comp, y.inv_hom_id, T.map_id, Category.comp_id, reassoc_of% h₆, hk,
      ← reassoc_of% h₄, ← N.map_comp_assoc, Category.assoc, σ'.inv_hom_id, Category.comp_id]
  refine (DerivedCategory.Plus.ι.map_comp _ _).trans ((key
    ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).app _)
    ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).app _)
    ((DerivedCategory.Plus.ι.commShiftIso n).app _)
    ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).app _) (h₀ _) (h₀ _) h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans
      ?_)
  simp only [Units.smul_def, Functor.map_zsmul, Functor.map_comp]
  rfl

end FurtherNotions.WebsterWilliamson
