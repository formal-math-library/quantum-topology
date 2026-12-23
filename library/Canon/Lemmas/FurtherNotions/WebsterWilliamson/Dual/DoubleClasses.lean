import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleConnecting
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleShift

/-!
# Classes from two connecting maps

Let `F₁ → F₂ → F₃` and `G₁ → G₂ → G₃` be short exact sequences of functors, where `F₃` is the
identity and `G₁` maps to a functor `W`, and `G₃ → F₁` a map. At a complex where this map is
invertible, the connecting maps give a map from the complex to the value of `W` shifted by two.

## Main definitions and results

* `WebsterWilliamson.doubleClass`: the map.
* `WebsterWilliamson.map_doubleClass`: exact functors.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {A A' : Type*} [Category* A] [Category* A'] [Abelian A] [Abelian A']
  [HasDerivedCategory A] [HasDerivedCategory A'] {F₁ F₂ F₃ G₁ G₂ G₃ W : A ⥤ A} [F₁.Additive]
  [F₂.Additive] [F₃.Additive] [G₁.Additive] [G₂.Additive] [G₃.Additive] [W.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₃] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [PreservesFiniteLimits G₃] [PreservesFiniteColimits G₃] [PreservesFiniteLimits W]
  [PreservesFiniteColimits W] (D : DoubleSequence F₁ F₂ F₃ G₁ G₂ G₃) (u : F₃ ≅ 𝟭 A) (τ : G₁ ⟶ W)

/-- The composite of the connecting maps of two exact sequences as a map from a complex. -/
def doubleClass (X : Plus A) [IsIso ((NatTrans.mapDerivedPlus D.γ).app X)] :
    X ⟶ (doubleShift W).obj X :=
  (NatIso.mapDerivedPlus u ≪≫ Functor.mapDerivedPlusId A).inv.app X ≫ doubleConnecting D X ≫
    ((NatTrans.mapDerivedPlus τ).app X)⟦(2 : ℤ)⟧'

theorem doubleClass_naturality {X Y : Plus A} (f : X ⟶ Y)
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app X)] [IsIso ((NatTrans.mapDerivedPlus D.γ).app Y)] :
    f ≫ doubleClass D u τ Y = doubleClass D u τ X ≫ (doubleShift W).map f := by
  have h₁ := (NatIso.mapDerivedPlus u ≪≫ Functor.mapDerivedPlusId A).inv.naturality f
  have h₂ := doubleConnecting_naturality D f
  have h₃ := congrArg (shiftFunctor _ (2 : ℤ)).map ((NatTrans.mapDerivedPlus τ).naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h₃
  simp only [Functor.id_map] at h₁
  simp only [doubleClass, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  rfl

variable {F₁' F₂' F₃' G₁' G₂' G₃' W' : A' ⥤ A'} [F₁'.Additive] [F₂'.Additive] [F₃'.Additive]
  [G₁'.Additive] [G₂'.Additive] [G₃'.Additive] [W'.Additive] [PreservesFiniteLimits F₁']
  [PreservesFiniteColimits F₁'] [PreservesFiniteLimits F₃'] [PreservesFiniteColimits F₃']
  [PreservesFiniteLimits G₁'] [PreservesFiniteColimits G₁'] [PreservesFiniteLimits G₃']
  [PreservesFiniteColimits G₃'] [PreservesFiniteLimits W'] [PreservesFiniteColimits W']
  (D' : DoubleSequence F₁' F₂' F₃' G₁' G₂' G₃') (u' : F₃' ≅ 𝟭 A') (τ' : G₁' ⟶ W') {H : A ⥤ A'}
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (e₁ : F₁ ⋙ H ≅ H ⋙ F₁') (e₂ : F₂ ⋙ H ≅ H ⋙ F₂') (e₃ : F₃ ⋙ H ≅ H ⋙ F₃')
  (i₁ : G₁ ⋙ H ≅ H ⋙ G₁') (i₂ : G₂ ⋙ H ≅ H ⋙ G₂') (i₃ : G₃ ⋙ H ≅ H ⋙ G₃') (κ : W ⋙ H ≅ H ⋙ W')
  (hα : ∀ X, H.map (D.α.app X) ≫ e₂.hom.app X = e₁.hom.app X ≫ D'.α.app (H.obj X))
  (hβ : ∀ X, H.map (D.β.app X) ≫ e₃.hom.app X = e₂.hom.app X ≫ D'.β.app (H.obj X))
  (hα' : ∀ X, H.map (D.α'.app X) ≫ i₂.hom.app X = i₁.hom.app X ≫ D'.α'.app (H.obj X))
  (hβ' : ∀ X, H.map (D.β'.app X) ≫ i₃.hom.app X = i₂.hom.app X ≫ D'.β'.app (H.obj X))
  (hγ : ∀ X, H.map (D.γ.app X) ≫ e₁.hom.app X = i₃.hom.app X ≫ D'.γ.app (H.obj X))
  (hu : ∀ X, H.map (u.hom.app X) = e₃.hom.app X ≫ u'.hom.app (H.obj X))
  (hτ : ∀ X, H.map (τ.app X) ≫ κ.hom.app X = i₁.hom.app X ≫ τ'.app (H.obj X))

include hα hβ hα' hβ' hγ hu hτ

/-- An exact functor takes the classes of exact sequences to such. -/
theorem map_doubleClass (X : Plus A) [IsIso ((NatTrans.mapDerivedPlus D.γ).app X)]
    [IsIso ((NatTrans.mapDerivedPlus D'.γ).app (H.mapDerivedPlus.obj X))] :
    H.mapDerivedPlus.map (doubleClass D u τ X) ≫ (doubleShiftIso κ).hom.app X =
      doubleClass D' u' τ' (H.mapDerivedPlus.obj X) := by
  let e : 𝟭 A ⋙ H ≅ H ⋙ 𝟭 A' := NatIso.ofComponents fun _ ↦ Iso.refl _
  have h₁ := map_doubleConnecting D D' e₁ e₂ e₃ i₁ i₂ i₃ hα hβ hα' hβ' hγ X
  have h₂ := map_mapDerivedPlus_app e₃ e (α := u.hom) (β := u'.hom)
    (fun X ↦ (Category.comp_id _).trans (hu X)) X
  have h₃ := map_mapDerivedPlusId_app e (fun _ ↦ rfl) X
  have h₄ := map_mapDerivedPlus_app i₁ κ hτ X
  have h₅ := (H.mapDerivedPlus.commShiftIso (2 : ℤ)).hom.naturality
    ((NatTrans.mapDerivedPlus τ).app X)
  have key {Φ : Plus A ⥤ Plus A'} {P : Plus A ⥤ Plus A} {P' : Plus A' ⥤ Plus A'}
      {N B C G V : Plus A} {B' C' G' V' : Plus A'} (U : B ≅ C) (I : C ≅ N) (U' : B' ≅ C')
      (I' : C' ≅ Φ.obj N) {d : B ⟶ P.obj G} {d' : B' ⟶ P'.obj G'} {τ : G ⟶ V} {τ' : G' ⟶ V'}
      {s₃ : Φ.obj B ⟶ B'} {s₁ : Φ.obj G ⟶ G'} {s : Φ.obj V ⟶ V'} {s₀ : Φ.obj C ⟶ C'}
      {cG : Φ.obj (P.obj G) ⟶ P'.obj (Φ.obj G)} {cV : Φ.obj (P.obj V) ⟶ P'.obj (Φ.obj V)}
      (h₁ : Φ.map d ≫ cG ≫ P'.map s₁ = s₃ ≫ d') (h₂ : Φ.map U.hom ≫ s₀ = s₃ ≫ U'.hom)
      (h₃ : Φ.map I.hom = s₀ ≫ I'.hom) (h₄ : Φ.map τ ≫ s = s₁ ≫ τ')
      (h₅ : Φ.map (P.map τ) ≫ cV = cG ≫ P'.map (Φ.map τ)) :
      Φ.map ((I.inv ≫ U.inv) ≫ d ≫ P.map τ) ≫ cV ≫ P'.map s =
        (I'.inv ≫ U'.inv) ≫ d' ≫ P'.map τ' := by
    have h₄ := congrArg P'.map h₄
    simp only [Functor.map_comp] at h₄
    have h₆ : Φ.map I.inv ≫ Φ.map U.inv ≫ s₃ = I'.inv ≫ U'.inv := by
      rw [← cancel_mono U'.hom, ← cancel_mono I'.hom]
      simp [← h₂, ← h₃, ← Functor.map_comp, ← Functor.map_comp_assoc]
    simp only [Functor.map_comp, Category.assoc, reassoc_of% h₅, h₄, reassoc_of% h₁,
      reassoc_of% h₆]
  exact key (Φ := H.mapDerivedPlus) (P := shiftFunctor _ (2 : ℤ)) (P' := shiftFunctor _ (2 : ℤ))
    ((NatIso.mapDerivedPlus u).app X) ((Functor.mapDerivedPlusId A).app X)
    ((NatIso.mapDerivedPlus u').app (H.mapDerivedPlus.obj X))
    ((Functor.mapDerivedPlusId A').app (H.mapDerivedPlus.obj X)) h₁ h₂ h₃ h₄ h₅

end WebsterWilliamson
