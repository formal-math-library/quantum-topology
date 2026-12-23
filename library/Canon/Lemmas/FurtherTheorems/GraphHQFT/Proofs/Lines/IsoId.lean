/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Action

/-!
# Isomorphisms over the unit of an acting group

## Main definitions

* `TensorCat.GroupAction.isoId`: an element that is the unit acts as the identity.

## Main results

* `TensorCat.GroupAction.moveIso_trans_isoId`: an isomorphism over the unit, moved by an element.
* `FurtherTheory.GraphHQFT.tensorIso_trans_app`: tensor products of isomorphisms to values of
  isomorphic functors.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C]

theorem comp_trans_app_hom {F : C ⥤ C} (θ : F ≅ 𝟭 C) {X Y X' Y' : C} {m : X ⟶ Y} {n : X' ⟶ Y'}
    {p : X ≅ F.obj X'} {q : Y ≅ F.obj Y'} (h : m ≫ q.hom = p.hom ≫ F.map n) :
    m ≫ (q ≪≫ θ.app Y').hom = (p ≪≫ θ.app X').hom ≫ n := by
  simp [reassoc_of% h]

/-- Tensor products of isomorphisms to values of isomorphic functors. -/
theorem tensorIso_trans_app [MonoidalCategory C] {F H : C ⥤ C} [F.Monoidal] [H.Monoidal]
    (θ : F ≅ H) [NatTrans.IsMonoidal θ.hom] : ∀ {m n : ℕ} (h : m = n) {X : Fin m → C}
      {Y : Fin n → C} (f : ∀ i, X i ≅ F.obj (Y (i.cast h))),
        tensorIso F h f ≪≫ θ.app _ = tensorIso H h fun i => f i ≪≫ θ.app _
  | 0, 0, _, _, _, _ => Iso.ext NatTrans.IsMonoidal.unit
  | m + 1, n + 1, h, X, Y, f => by
    have ih := tensorIso_trans_app θ (Nat.succ.inj h) (X := fun i => X i.succ)
      (Y := fun i => Y i.succ) fun i => f i.succ
    have ht := NatTrans.IsMonoidal.tensor (τ := θ.hom) (Y 0) (tensorObj fun i => Y i.succ)
    refine Iso.ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))))
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (_ ⊗ₘ ·) (congrArg Iso.hom ih))

end FurtherTheory.GraphHQFT

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a b c d : G} {X Y Z : C}

/-- An element that is the unit acts as the identity. -/
def isoId (h : a = 1) : T.F a ≅ 𝟭 C :=
  T.congrIso h ≪≫ T.unitIso

instance (h : a = 1) : NatTrans.IsMonoidal (T.isoId h).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((T.congrIso h).hom ≫ T.unitIso.hom))

/-- An isomorphism over the unit, moved by an element. -/
theorem moveIso_trans_isoId (hb : b = 1) (hc : c = 1) (h : c * d = a * b) (had : a = d)
    (f : X ≅ (T.F b).obj Y) : T.moveIso h f ≪≫ (T.isoId hc).app _ =
      (T.F a).mapIso (f ≪≫ (T.isoId hb).app Y) ≪≫ (T.congrIso had).app Y := by
  subst hb hc had
  have h₁ := T.compIso_moveIso h f (one_mul a) (mul_one a)
  rw [T.one_compIso, T.compIso_one] at h₁
  ext
  simpa [isoId, congrIso] using congrArg Iso.hom h₁

theorem compIso_trans_isoId (ha : a = 1) (hb : b = 1) (hc : c = 1) (h : a * b = c)
    (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F b).obj Z) : T.compIso h f g ≪≫ (T.isoId hc).app Z =
      (f ≪≫ (T.isoId ha).app Y) ≪≫ g ≪≫ (T.isoId hb).app Z := by
  subst ha hb hc
  rw [T.one_compIso]
  ext
  simp [isoId, congrIso]

theorem trans_unitIso_trans_isoId (h : a = 1) (f : X ≅ Y) (g : Y ≅ Z) :
    (f ≪≫ g ≪≫ (T.unitIso.app Z).symm ≪≫ (T.congrIso h.symm).app Z) ≪≫ (T.isoId h).app Z =
      f ≪≫ g := by
  subst h
  ext
  simp [isoId, congrIso]

theorem compIso_symm_isoId {X' : C} (ha : a = 1) (hb : b = 1) (hc : c = 1) (h : a * b = c)
    (m : X ≅ X') (l : Z ≅ X') (e : Y ≅ (T.F b).obj Z) :
    T.compIso h (m ≪≫ ((e ≪≫ (T.isoId hb).app Z) ≪≫ l).symm ≪≫ (T.unitIso.app Y).symm ≪≫
      (T.congrIso ha.symm).app Y) e =
        m ≪≫ l.symm ≪≫ (T.unitIso.app Z).symm ≪≫ (T.congrIso hc.symm).app Z := by
  have key : ∀ {Y Z : C} {f g : Y ≅ Z} {Z' : C} (e : Z ≅ Z'), f ≪≫ e = g ≪≫ e → f = g :=
    fun {_ _ f g _} e h => by simpa using congrArg (· ≪≫ e.symm) h
  refine key ((T.isoId hc).app Z) ?_
  rw [T.trans_unitIso_trans_isoId, T.compIso_trans_isoId ha hb, T.trans_unitIso_trans_isoId]
  ext
  simp

end TensorCat.GroupAction

end
