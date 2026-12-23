import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConnectingShift
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SquareMaps

/-!
# Composites of two connecting maps

Let `F₁ → F₂ → F₃` and `G₁ → G₂ → G₃` be short exact sequences of functors, and `G₃ → F₁` a map. At
a complex where this map is invertible, the two connecting maps give a map from the value of `F₃` to
that of `G₁` shifted by two.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.doubleConnecting`: the composite of the connecting maps.
* `FurtherNotions.WebsterWilliamson.doubleConnecting_shift`: shifted complexes.
* `FurtherNotions.WebsterWilliamson.map_doubleConnecting`: exact functors.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F₁ F₂ F₃ G₁ G₂ G₃ : A ⥤ B} [F₁.Additive] [F₂.Additive] [F₃.Additive]
  [G₁.Additive] [G₂.Additive] [G₃.Additive] [PreservesFiniteLimits F₁]
  [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁] [PreservesFiniteLimits G₃]
  [PreservesFiniteColimits G₃]

/-- Short exact sequences of functors, with a map from the quotient of one to the kernel of the
other. -/
structure DoubleSequence (F₁ F₂ F₃ G₁ G₂ G₃ : A ⥤ B) where
  /-- The map from the kernel of the first sequence. -/
  α : F₁ ⟶ F₂
  /-- The map to the quotient of the first sequence. -/
  β : F₂ ⟶ F₃
  w : ∀ X, α.app X ≫ β.app X = 0
  h : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).ShortExact
  /-- The map from the kernel of the second sequence. -/
  α' : G₁ ⟶ G₂
  /-- The map to the quotient of the second sequence. -/
  β' : G₂ ⟶ G₃
  w' : ∀ X, α'.app X ≫ β'.app X = 0
  h' : ∀ X, (ShortComplex.mk (α'.app X) (β'.app X) (w' X)).ShortExact
  /-- The map from the quotient of the second sequence to the kernel of the first. -/
  γ : G₃ ⟶ F₁

variable (D : DoubleSequence F₁ F₂ F₃ G₁ G₂ G₃)

/-- The composite of the connecting maps of two exact sequences. -/
def doubleConnecting (X : DerivedCategory.Plus A) [IsIso ((NatTrans.mapDerivedPlus D.γ).app X)] :
    F₃.mapDerivedPlus.obj X ⟶ (G₁.mapDerivedPlus.obj X)⟦(2 : ℤ)⟧ :=
  (NatTrans.connectingPlus D.α D.β D.w D.h).app X ≫ (inv ((NatTrans.mapDerivedPlus D.γ).app X) ≫
    (NatTrans.connectingPlus D.α' D.β' D.w' D.h').app X)⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).inv.app _

/-- The composite of connecting maps is natural in the complex. -/
theorem doubleConnecting_naturality {X Y : DerivedCategory.Plus A} (f : X ⟶ Y)
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app X)] [IsIso ((NatTrans.mapDerivedPlus D.γ).app Y)] :
    F₃.mapDerivedPlus.map f ≫ doubleConnecting D Y =
      doubleConnecting D X ≫ (G₁.mapDerivedPlus.map f)⟦(2 : ℤ)⟧' := by
  have h₁ := (NatTrans.connectingPlus D.α D.β D.w D.h).naturality f
  have h₂ := (NatTrans.connectingPlus D.α' D.β' D.w' D.h').naturality f
  have h₃ := (NatTrans.mapDerivedPlus D.γ).naturality f
  have h₄ := (shiftFunctorAdd' (DerivedCategory.Plus B) (1 : ℤ) 1 2 rfl).inv.naturality
    (G₁.mapDerivedPlus.map f)
  have h₅ : F₁.mapDerivedPlus.map f ≫ inv ((NatTrans.mapDerivedPlus D.γ).app Y) =
      inv ((NatTrans.mapDerivedPlus D.γ).app X) ≫ G₃.mapDerivedPlus.map f := by
    rw [IsIso.comp_inv_eq, Category.assoc, h₃, IsIso.inv_hom_id_assoc]
  simp only [Functor.comp_map] at h₁ h₂ h₄
  simp only [doubleConnecting, Category.assoc]
  rw [reassoc_of% h₁, ← Functor.map_comp_assoc, reassoc_of% h₅, h₂, ← h₄, ← Functor.map_comp_assoc]
  simp only [Category.assoc]

/-- The composite of connecting maps for a shifted complex. -/
theorem doubleConnecting_shift (X : DerivedCategory.Plus A) (n : ℤ)
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app X)]
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app (X⟦n⟧))] :
    doubleConnecting D (X⟦n⟧) ≫ ((G₁.mapDerivedPlus.commShiftIso n).hom.app X)⟦(2 : ℤ)⟧' =
      (F₃.mapDerivedPlus.commShiftIso n).hom.app X ≫ (doubleConnecting D X)⟦n⟧' ≫
        (shiftComm (G₁.mapDerivedPlus.obj X) 2 n).hom := by
  let u := inv ((NatTrans.mapDerivedPlus D.γ).app X) ≫
    (NatTrans.connectingPlus D.α' D.β' D.w' D.h').app X
  have key {T : _ ⥤ DerivedCategory.Plus B} {P Q Q' : DerivedCategory.Plus B} (q : Q ≅ Q')
      {f : P ⟶ T.obj Q} {f' : P ⟶ T.obj Q'} (hf : f ≫ T.map q.hom = n.negOnePow • f') :
      f = n.negOnePow • (f' ≫ T.map q.inv) := by
    rw [← cancel_mono (T.map q.hom), hf]
    simp [Units.smul_def, ← Functor.map_comp]
  have hz {P Q Y Z : DerivedCategory.Plus B} (f : P ⟶ Q⟦(1 : ℤ)⟧) (g : Q ⟶ Y) (k : Y⟦(1 : ℤ)⟧ ⟶ Z) :
      (n.negOnePow • f) ≫ (n.negOnePow • g)⟦(1 : ℤ)⟧' ≫ k = f ≫ g⟦(1 : ℤ)⟧' ≫ k := by
    simp only [Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have h₁ := key ((F₁.mapDerivedPlus.commShiftIso n).app X) (connectingPlus_shift D.w D.h X n)
  have h₂ := key ((G₁.mapDerivedPlus.commShiftIso n).app X) (connectingPlus_shift D.w' D.h' X n)
  have h₃ := NatTrans.shift_app_comm (NatTrans.mapDerivedPlus D.γ) n X
  have h₄ : inv ((NatTrans.mapDerivedPlus D.γ).app (X⟦n⟧)) ≫
      (NatTrans.connectingPlus D.α' D.β' D.w' D.h').app (X⟦n⟧) = n.negOnePow •
        ((F₁.mapDerivedPlus.commShiftIso n).hom.app X ≫ u⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory.Plus B) (1 : ℤ) n).hom.app _ ≫
            (shiftFunctor _ (1 : ℤ)).map ((G₁.mapDerivedPlus.commShiftIso n).inv.app X)) := by
    rw [IsIso.inv_comp_eq, h₂]
    simp only [u, Units.smul_def, Preadditive.comp_zsmul, Functor.map_comp, Category.assoc]
    rw [← reassoc_of% h₃, ← Functor.map_comp_assoc, IsIso.hom_inv_id]
    simp
  have h₅ := shift_comp_shiftFunctorAdd' (1 : ℤ) 1 2 n rfl
    ((F₃.mapDerivedPlus.commShiftIso n).hom.app X)
    ((NatTrans.connectingPlus D.α D.β D.w D.h).app X) u
    ((F₁.mapDerivedPlus.commShiftIso n).app X) ((G₁.mapDerivedPlus.commShiftIso n).inv.app X)
  rw [← cancel_mono ((shiftFunctor _ (2 : ℤ)).map ((G₁.mapDerivedPlus.commShiftIso n).inv.app X))]
  simp only [Category.assoc]
  refine Eq.trans ?_ h₅
  rw [← Functor.map_comp, Iso.hom_inv_id_app]
  refine (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans ?_
  rw [Category.comp_id, doubleConnecting, h₁, h₄]
  exact (hz _ _ _).trans (by simp only [Category.assoc]; rfl)

variable {A' B' : Type*} [Category* A'] [Category* B'] [Abelian A'] [Abelian B']
  [HasDerivedCategory A'] [HasDerivedCategory B'] {F₁' F₂' F₃' G₁' G₂' G₃' : A' ⥤ B'}
  [F₁'.Additive] [F₂'.Additive] [F₃'.Additive] [G₁'.Additive] [G₂'.Additive] [G₃'.Additive]
  [PreservesFiniteLimits F₁'] [PreservesFiniteColimits F₁'] [PreservesFiniteLimits F₃']
  [PreservesFiniteColimits F₃'] [PreservesFiniteLimits G₁'] [PreservesFiniteColimits G₁']
  [PreservesFiniteLimits G₃'] [PreservesFiniteColimits G₃']
  (D' : DoubleSequence F₁' F₂' F₃' G₁' G₂' G₃') {H : A ⥤ A'} {K : B ⥤ B'} [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [K.Additive] [PreservesFiniteLimits K]
  [PreservesFiniteColimits K]
  (e₁ : F₁ ⋙ K ≅ H ⋙ F₁') (e₂ : F₂ ⋙ K ≅ H ⋙ F₂') (e₃ : F₃ ⋙ K ≅ H ⋙ F₃')
  (i₁ : G₁ ⋙ K ≅ H ⋙ G₁') (i₂ : G₂ ⋙ K ≅ H ⋙ G₂') (i₃ : G₃ ⋙ K ≅ H ⋙ G₃')
  (hα : ∀ X, K.map (D.α.app X) ≫ e₂.hom.app X = e₁.hom.app X ≫ D'.α.app (H.obj X))
  (hβ : ∀ X, K.map (D.β.app X) ≫ e₃.hom.app X = e₂.hom.app X ≫ D'.β.app (H.obj X))
  (hα' : ∀ X, K.map (D.α'.app X) ≫ i₂.hom.app X = i₁.hom.app X ≫ D'.α'.app (H.obj X))
  (hβ' : ∀ X, K.map (D.β'.app X) ≫ i₃.hom.app X = i₂.hom.app X ≫ D'.β'.app (H.obj X))
  (hγ : ∀ X, K.map (D.γ.app X) ≫ e₁.hom.app X = i₃.hom.app X ≫ D'.γ.app (H.obj X))

include hα hβ hα' hβ' hγ

/-- An exact functor takes composites of connecting maps to such. -/
theorem map_doubleConnecting (X : DerivedCategory.Plus A)
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app X)]
    [IsIso ((NatTrans.mapDerivedPlus D'.γ).app (H.mapDerivedPlus.obj X))] :
    K.mapDerivedPlus.map (doubleConnecting D X) ≫
        (K.mapDerivedPlus.commShiftIso (2 : ℤ)).hom.app _ ≫
          ((Functor.mapDerivedPlusSquare G₁ K H G₁' i₁).hom.app X)⟦(2 : ℤ)⟧' =
      (Functor.mapDerivedPlusSquare F₃ K H F₃' e₃).hom.app X ≫
        doubleConnecting D' (H.mapDerivedPlus.obj X) := by
  have h₁ := map_connectingPlus D.w D.h D'.w D'.h e₁ e₂ e₃ hα hβ X
  have h₂ := map_connectingPlus D.w' D.h' D'.w' D'.h' i₁ i₂ i₃ hα' hβ' X
  have h₃ := map_mapDerivedPlus_app i₃ e₁ hγ X
  have h₄ := (K.mapDerivedPlus.commShiftIso (1 : ℤ)).hom.naturality
    (inv ((NatTrans.mapDerivedPlus D.γ).app X) ≫
      (NatTrans.connectingPlus D.α' D.β' D.w' D.h').app X)
  have h₅ := (shiftFunctorAdd' (DerivedCategory.Plus B') (1 : ℤ) 1 2 rfl).inv.naturality
    ((Functor.mapDerivedPlusSquare G₁ K H G₁' i₁).hom.app X)
  have h₆ : K.mapDerivedPlus.map (inv ((NatTrans.mapDerivedPlus D.γ).app X) ≫
      (NatTrans.connectingPlus D.α' D.β' D.w' D.h').app X) ≫
        (K.mapDerivedPlus.commShiftIso (1 : ℤ)).hom.app _ ≫
          ((Functor.mapDerivedPlusSquare G₁ K H G₁' i₁).hom.app X)⟦(1 : ℤ)⟧' =
      (Functor.mapDerivedPlusSquare F₁ K H F₁' e₁).hom.app X ≫
        inv ((NatTrans.mapDerivedPlus D'.γ).app (H.mapDerivedPlus.obj X)) ≫
          (NatTrans.connectingPlus D'.α' D'.β' D'.w' D'.h').app (H.mapDerivedPlus.obj X) := by
    rw [Functor.map_comp, Category.assoc, h₂, Functor.map_inv, IsIso.inv_comp_eq, reassoc_of% h₃,
      IsIso.hom_inv_id_assoc]
  have key {κ : DerivedCategory.Plus B ⥤ DerivedCategory.Plus B'} {T : _ ⥤ DerivedCategory.Plus B}
      {T' : _ ⥤ DerivedCategory.Plus B'} {P Q Y S : DerivedCategory.Plus B}
      {P' Q' Y' Z Z' : DerivedCategory.Plus B'} (m : S ≅ T.obj (T.obj Y)) {d : P ⟶ T.obj Q}
      {u : Q ⟶ T.obj Y} {c₁ : κ.obj (T.obj Q) ⟶ T'.obj (κ.obj Q)}
      {c₂ : κ.obj (T.obj (T.obj Y)) ⟶ T'.obj (κ.obj (T.obj Y))}
      {c₃ : κ.obj (T.obj Y) ⟶ T'.obj (κ.obj Y)} {m₁ : T'.obj (T'.obj (κ.obj Y)) ⟶ Z}
      {m₂ : T'.obj (T'.obj Y') ⟶ Z'} {n : Z ⟶ Z'} {y : κ.obj Y ⟶ Y'} {q : κ.obj Q ⟶ Q'}
      {p : κ.obj P ⟶ P'} {d' : P' ⟶ T'.obj Q'} {u' : Q' ⟶ T'.obj Y'}
      (h₁ : κ.map d ≫ c₁ ≫ T'.map q = p ≫ d') (h₄ : κ.map (T.map u) ≫ c₂ = c₁ ≫ T'.map (κ.map u))
      (h₅ : T'.map (T'.map y) ≫ m₂ = m₁ ≫ n) (h₆ : κ.map u ≫ c₃ ≫ T'.map y = q ≫ u') :
      κ.map (d ≫ T.map u ≫ m.inv) ≫ (κ.map m.hom ≫ c₂ ≫ T'.map c₃ ≫ m₁) ≫ n =
        p ≫ d' ≫ T'.map u' ≫ m₂ := by
    have h₆ := congrArg T'.map h₆
    simp only [Functor.map_comp] at h₆
    simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc, ← h₅, reassoc_of% h₄,
      reassoc_of% h₆, reassoc_of% h₁]
  rw [Functor.commShiftIso_add' K.mapDerivedPlus (show (1 : ℤ) + 1 = 2 from rfl),
    Functor.CommShift.isoAdd'_hom_app]
  exact key (κ := K.mapDerivedPlus) (T := shiftFunctor _ (1 : ℤ)) (T' := shiftFunctor _ (1 : ℤ))
    ((shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).app (G₁.mapDerivedPlus.obj X)) h₁ h₄ h₅ h₆

end FurtherNotions.WebsterWilliamson
