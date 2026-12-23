/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.InvarianceProducts

/-!
# Inverse images of external products of classes

Along `(X × J) × A ⟶ X × (J × A)` followed by the action, the inverse image of an external
product of classes out of the point of an invariant module is the external product of the inverse
image of the first class along the projection with the second.

## Main results

* `LanglandsSatake.PointProducts.exists_gradedPost_gradedMap_extClasses_eq`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake.PointProducts

open PullbackSystem ExternalSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M}
  [hc : ∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  {E : ExternalSystem Φ} {N : AssociatorSystem E} (U : PointProducts N)
  [∀ P Q, IsIso (U.iota P Q)] {X J A : V}
  {act prA : (E.tensor.obj J).obj A ⟶ A} {prX : (E.tensor.obj X).obj J ⟶ X}
  (lam : Φ.pull prA ≅ (E.ext J A).obj ((Φ.pull (U.terminal.from J)).obj U.O))
  (hlam : (Φ.compMap prA (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
    (U.terminal.hom_ext _ _)).app U.O ≫ lam.hom.app _ = U.iota J A)
  (kap : Φ.pull prX ≅ (E.ext X J).flip.obj ((Φ.pull (U.terminal.from J)).obj U.O))
  (hkap : (Φ.compMap prX (U.terminal.from X) (U.terminal.from ((E.tensor.obj X).obj J))
    (U.terminal.hom_ext _ _)).app U.O ≫ kap.hom.app _ = U.iota X J)
  {B : M A} (i : (Φ.pull act).obj B ⟶ (Φ.pull prA).obj B)
  (hi : ∀ y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n,
    Φ.actClasses U.O act (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
        (U.terminal.hom_ext _ _) (gradedOf i) y =
      Φ.actClasses U.O prA (U.terminal.from A) _ (U.terminal.hom_ext _ _)
        (gradedOf (𝟙 ((Φ.pull prA).obj B))) y)

include hlam hkap hi in
/-- **Invariance on external products of classes**: the inverse image along `h` of `x ⊠ y` is
`prX^* x ⊠ y`, by one isomorphism of the sources and the map of the invariance on the targets. -/
theorem exists_gradedPost_gradedMap_extClasses_eq (C : M X) :
    ∃ w : (Φ.pull (N.assocV X J A ≫ E.tmap (𝟙 X) act)).obj
          (((E.ext X A).obj ((Φ.pull (U.terminal.from X)).obj U.O)).obj
            ((Φ.pull (U.terminal.from A)).obj U.O)) ⟶
        ((E.ext ((E.tensor.obj X).obj J) A).obj
          ((Φ.pull prX).obj ((Φ.pull (U.terminal.from X)).obj U.O))).obj
            ((Φ.pull (U.terminal.from A)).obj U.O),
      IsIso w ∧ ∀ (x : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from X)).obj U.O) C n)
        (y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n),
        gradedPost (gradedMap (Φ.pull (N.assocV X J A ≫ E.tmap (𝟙 X) act)) (E.extClasses x y))
            (N.invarianceMap lam kap i rfl C) =
          gradedPre w (E.extClasses (gradedMap (Φ.pull prX) x) y) := by
  let h := N.assocV X J A ≫ E.tmap (𝟙 X) act
  let c := (Φ.compMap h (U.terminal.from _) (U.terminal.from _)
    (U.terminal.hom_ext _ _)).app U.O ≫ (Φ.pull h).map (U.iota X A)
  let c' := U.iota ((E.tensor.obj X).obj J) A ≫
    ((E.ext ((E.tensor.obj X).obj J) A).map ((Φ.compMap prX (U.terminal.from X)
      (U.terminal.from _) (U.terminal.hom_ext _ _)).app U.O)).app _
  refine ⟨inv c ≫ c', inferInstance, fun x y => ?_⟩
  have key := U.actClasses_pointBox_of_invariance lam hlam kap hkap i hi x y
  have hl : ∀ z : ∀ n, Ext.{w} _ _ n, Φ.actClasses U.O h (U.terminal.from _) (U.terminal.from _)
      (U.terminal.hom_ext _ _) (gradedOf (N.invarianceMap lam kap i rfl C))
        (gradedPre (U.iota X A) z) =
      gradedPre c (gradedPost (gradedMap (Φ.pull h) z) (N.invarianceMap lam kap i rfl C)) :=
    fun z => by
      change gradedComp (gradedPre _ (gradedMap (Φ.pull h) (gradedPre _ z))) (gradedOf _) = _
      rw [gradedComp_gradedOf, gradedMap_gradedPre, gradedPre_gradedPre, gradedPre_gradedPost]
  have hr : gradedPre (U.iota ((E.tensor.obj X).obj J) A) (E.extClasses
      (Φ.actClasses U.O prX (U.terminal.from X) (U.terminal.from _) (U.terminal.hom_ext _ _)
        (gradedOf (𝟙 ((Φ.pull prX).obj C))) x) y) =
      gradedPre c' (E.extClasses (gradedMap (Φ.pull prX) x) y) := by
    have hx : Φ.actClasses U.O prX (U.terminal.from X) (U.terminal.from _)
        (U.terminal.hom_ext _ _) (gradedOf (𝟙 ((Φ.pull prX).obj C))) x =
        gradedPre ((Φ.compMap prX (U.terminal.from X) (U.terminal.from _)
          (U.terminal.hom_ext _ _)).app U.O) (gradedMap (Φ.pull prX) x) :=
      (gradedComp_gradedOf _ _).trans (gradedPost_id _)
    rw [hx, extClasses, extClasses, gradedMap_gradedPre, gradedPre_gradedComp, gradedPre_gradedPre]
    rfl
  calc _ = gradedPre (inv c) (gradedPre c
        (gradedPost (gradedMap (Φ.pull h) (E.extClasses x y))
          (N.invarianceMap lam kap i rfl C))) := by
        rw [gradedPre_gradedPre, IsIso.inv_hom_id, gradedPre_id]
    _ = gradedPre (inv c) (gradedPre c' (E.extClasses (gradedMap (Φ.pull prX) x) y)) :=
        congrArg (gradedPre (inv c)) ((hl _).symm.trans (key.trans hr))
    _ = _ := gradedPre_gradedPre _ _ _

end LanglandsSatake.PointProducts

end
