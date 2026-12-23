import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleShift
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TwistedClasses

/-!
# Exact functors with a shift by two, at shifted complexes

An exact endofunctor with a shift by two commutes with shifts. The isomorphisms that say that exact
functors commute with such endofunctors respect this.

## Main definitions and results

* `WebsterWilliamson.doubleShiftComm W n N`: the value at a shifted complex.
* `WebsterWilliamson.doubleShiftIso_shift`: exact functors that commute with the endofunctors.
* `WebsterWilliamson.shift_twistedClass`: the maps that maps to and from twists give.
-/

open CategoryTheory Limits DerivedCategory FurtherNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B]

section

variable (W : A ⥤ A) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

/-- The value of an exact functor with a shift by two at a shifted complex. -/
def doubleShiftComm (n : ℤ) (N : Plus A) :
    (doubleShift W).obj (N⟦n⟧) ≅ ((doubleShift W).obj N)⟦n⟧ :=
  (shiftFunctor _ (2 : ℤ)).mapIso ((W.mapDerivedPlus.commShiftIso n).app N) ≪≫
    (shiftComm _ (2 : ℤ) n).symm

end

instance {A' C : Type*} [Category* A'] [Category* C] [Abelian A'] [Abelian C]
    [HasDerivedCategory A'] [HasDerivedCategory C] (F : A ⥤ B) (G : B ⥤ C) (F' : A ⥤ A')
    (G' : A' ⥤ C) [F.Additive] [G.Additive] [F'.Additive] [G'.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] [PreservesFiniteLimits G']
    [PreservesFiniteColimits G'] (α : F ⋙ G ≅ F' ⋙ G') :
    NatTrans.CommShift (Functor.mapDerivedPlusSquare F G F' G' α).hom ℤ := by
  have : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  have : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits F G
  have : PreservesFiniteLimits (F' ⋙ G') := comp_preservesFiniteLimits F' G'
  have : PreservesFiniteColimits (F' ⋙ G') := comp_preservesFiniteColimits F' G'
  have : NatTrans.CommShift (F'.mapDerivedPlusComp G').symm.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (F'.mapDerivedPlusComp G').inv ℤ)
  have : NatTrans.CommShift (F'.mapDerivedPlusComp G').hom ℤ :=
    NatTrans.CommShift.of_iso_inv (F'.mapDerivedPlusComp G').symm ℤ
  exact inferInstanceAs (NatTrans.CommShift ((F.mapDerivedPlusComp G).inv ≫
    NatTrans.mapDerivedPlus α.hom ≫ (F'.mapDerivedPlusComp G').hom) ℤ)

variable {W : A ⥤ A} {W' : B ⥤ B} {F : A ⥤ B} [W.Additive] [W'.Additive] [F.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W] [PreservesFiniteLimits W']
  [PreservesFiniteColimits W'] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact functors that commute with the endofunctors are compatible with shifts. -/
theorem doubleShiftIso_shift (e : W ⋙ F ≅ F ⋙ W') (n : ℤ) (N : Plus A) :
    F.mapDerivedPlus.map (doubleShiftComm W n N).hom ≫
        (F.mapDerivedPlus.commShiftIso n).hom.app ((doubleShift W).obj N) ≫
          ((doubleShiftIso e).hom.app N)⟦n⟧' =
      (doubleShiftIso e).hom.app (N⟦n⟧) ≫
        (doubleShift W').map ((F.mapDerivedPlus.commShiftIso n).hom.app N) ≫
          (doubleShiftComm W' n (F.mapDerivedPlus.obj N)).hom := by
  have h₁ := congrArg (shiftFunctor (Plus B) (2 : ℤ)).map
    (NatTrans.shift_app_comm (Functor.mapDerivedPlusSquare W F F W' e).hom n N)
  have h₂ := Functor.map_shiftFunctorComm F.mapDerivedPlus (W.mapDerivedPlus.obj N) (2 : ℤ) n
  have h₃ := (F.mapDerivedPlus.commShiftIso (2 : ℤ)).hom.naturality
    ((W.mapDerivedPlus.commShiftIso n).hom.app N)
  have h₄ := shiftComm_hom_comp ((Functor.mapDerivedPlusSquare W F F W' e).hom.app N) (2 : ℤ) n
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h₁
  simp only [Functor.map_comp, Functor.comp_obj, Functor.comp_map, Category.assoc] at h₁ h₂ h₃ h₄
  have key {U : Plus A ⥤ Plus B} {T : Plus B ⥤ Plus B} {P Q R : Plus A}
      {V₁ V₂ V₃ V₄ V₅ V₆ V₇ V₈ V₉ : Plus B} {a : P ⟶ Q} (s : R ≅ Q) {c : U.obj R ⟶ T.obj V₁}
      {d : V₁ ⟶ V₂} {q : V₂ ⟶ V₃} (s' : T.obj V₂ ≅ V₄) (s'' : T.obj V₃ ≅ V₅) (x : U.obj Q ≅ V₆)
      (y : V₆ ≅ V₄) {r : V₄ ⟶ V₅} {b : U.obj P ⟶ V₇} {u : V₇ ⟶ V₆} {v : V₇ ⟶ V₈} {w : V₈ ⟶ V₉}
      {z : V₉ ⟶ V₅} (h₂ : U.map s.hom = c ≫ T.map d ≫ s'.hom ≫ y.inv ≫ x.inv)
      (h₃ : U.map a ≫ x.hom = b ≫ u) (h₄ : s'.hom ≫ r = T.map q ≫ s''.hom)
      (h₁ : u ≫ y.hom ≫ r = v ≫ w ≫ z) :
      U.map (a ≫ s.inv) ≫ c ≫ T.map (d ≫ q) = (b ≫ v) ≫ w ≫ z ≫ s''.inv := by
    have h₅ : c ≫ T.map d = U.map s.hom ≫ x.hom ≫ y.hom ≫ s'.inv := by
      rw [h₂]
      simp
    have h₆ : s'.inv ≫ T.map q = r ≫ s''.inv := by
      rw [Iso.inv_comp_eq, reassoc_of% h₄, Iso.hom_inv_id, Category.comp_id]
    rw [T.map_comp, reassoc_of% h₅, ← U.map_comp_assoc, Category.assoc, s.inv_hom_id,
      Category.comp_id, reassoc_of% h₃, h₆, reassoc_of% h₁, Category.assoc]
  exact key (U := F.mapDerivedPlus) (T := shiftFunctor (Plus B) n) (shiftComm _ (2 : ℤ) n)
    (shiftComm _ (2 : ℤ) n) (shiftComm _ (2 : ℤ) n) ((F.mapDerivedPlus.commShiftIso (2 : ℤ)).app _)
    ((shiftFunctor _ (2 : ℤ)).mapIso ((F.mapDerivedPlus.commShiftIso n).app _)) h₂ h₃ h₄ h₁

/-- The maps that maps to and from twists give are compatible with shifts. -/
theorem shift_twistedClass (e : W ⋙ F ≅ F ⋙ W') (n : ℤ) {N N' : Plus A}
    {c : F.mapDerivedPlus.obj N ⟶ (doubleShift W').obj (F.mapDerivedPlus.obj N)}
    {c' : F.mapDerivedPlus.obj (N⟦n⟧) ⟶ (doubleShift W').obj (F.mapDerivedPlus.obj (N⟦n⟧))}
    {d : (F.mapDerivedPlus.obj N)⟦n⟧ ⟶ (doubleShift W').obj ((F.mapDerivedPlus.obj N)⟦n⟧)}
    (h : (F.mapDerivedPlus.commShiftIso n).inv.app N ≫ c' =
      d ≫ (doubleShift W').map ((F.mapDerivedPlus.commShiftIso n).inv.app N))
    (h' : d ≫ (doubleShiftComm W' n _).hom = c⟦n⟧' ) (τ : (doubleShift W).obj N ⟶ N') :
    (twistedClass (doubleShiftIso e) c τ)⟦n⟧' ≫ (F.mapDerivedPlus.commShiftIso n).inv.app N' =
      (F.mapDerivedPlus.commShiftIso n).inv.app N ≫ twistedClass (doubleShiftIso e) c'
        ((doubleShiftComm W n N).hom ≫ τ⟦n⟧' ) := by
  have key {V₁ V₂ V₃ V₄ V₅ V₆ : Plus B} (x : V₁ ≅ V₂) (y : V₂ ≅ V₃) (z : V₃ ≅ V₄) (a : V₁ ≅ V₅)
      (b : V₅ ≅ V₆) (g : V₆ ≅ V₄) (h : x.hom ≫ y.hom ≫ z.hom = a.hom ≫ b.hom ≫ g.hom) :
      b.inv ≫ a.inv ≫ x.hom = g.hom ≫ z.inv ≫ y.inv := by
    rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  have h₁ := key (F.mapDerivedPlus.mapIso (doubleShiftComm W n N))
    ((F.mapDerivedPlus.commShiftIso n).app _)
    ((shiftFunctor _ n).mapIso ((doubleShiftIso e).app N)) ((doubleShiftIso e).app (N⟦n⟧))
    ((doubleShift W').mapIso ((F.mapDerivedPlus.commShiftIso n).app N)) (doubleShiftComm W' n _)
    (doubleShiftIso_shift e n N)
  have h₂ := (F.mapDerivedPlus.commShiftIso n).inv.naturality τ
  simp only [Functor.comp_map, Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv] at h₁ h₂
  rw [twistedClass, twistedClass, reassoc_of% h, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, ← h']
  simp only [Category.assoc]
  rw [h₂, reassoc_of% h₁]
  rfl

end WebsterWilliamson
