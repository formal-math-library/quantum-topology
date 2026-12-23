/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.InvarianceExternal

/-!
# Inverse images of external products of classes along a chart of the second factor

The invariance of external products of classes, read after a map `g` into the second factor, as
the graphs of the last window are to their lattices: along any map equal to `1 × g` followed by
`(X × J) × A ⟶ X × (J × A)` and the action, `x ⊠ y` is carried to `prX^* x ⊠ g^* y` by one
isomorphism of the sources and one of the targets.

## Main results

* `LanglandsSatake.PointProducts.exists_gradedPost_gradedMap_extClasses_eq_comp`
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
  [hid : ∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  {E : ExternalSystem Φ}
  [hθ : ∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  {N : AssociatorSystem E}
  [hN : ∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)]
  (U : PointProducts N) [∀ P Q, IsIso (U.iota P Q)] {X J A A' : V}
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
  (g : A' ⟶ A) {h : (E.tensor.obj ((E.tensor.obj X).obj J)).obj A' ⟶ (E.tensor.obj X).obj A}
  (hh : E.tmap (𝟙 _) g ≫ N.assocV X J A ≫ E.tmap (𝟙 X) act = h)

include hlam hkap hi hh in
/-- **Invariance on external products of classes after a map into the second factor.** -/
theorem exists_gradedPost_gradedMap_extClasses_eq_comp [IsIso i] (C : M X) :
    ∃ (w : (Φ.pull h).obj (((E.ext X A).obj ((Φ.pull (U.terminal.from X)).obj U.O)).obj
          ((Φ.pull (U.terminal.from A)).obj U.O)) ⟶
        ((E.ext ((E.tensor.obj X).obj J) A').obj
          ((Φ.pull prX).obj ((Φ.pull (U.terminal.from X)).obj U.O))).obj
            ((Φ.pull g).obj ((Φ.pull (U.terminal.from A)).obj U.O)))
      (m : (Φ.pull h).obj (((E.ext X A).obj C).obj B) ⟶
        ((E.ext ((E.tensor.obj X).obj J) A').obj ((Φ.pull prX).obj C)).obj ((Φ.pull g).obj B)),
      IsIso w ∧ IsIso m ∧ ∀ (x : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from X)).obj U.O) C n)
        (y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n),
        gradedPost (gradedMap (Φ.pull h) (E.extClasses x y)) m =
          gradedPre w (E.extClasses (gradedMap (Φ.pull prX) x) (gradedMap (Φ.pull g) y)) := by
  let h₁ := E.tmap (𝟙 ((E.tensor.obj X).obj J)) g
  let h₀ := N.assocV X J A ≫ E.tmap (𝟙 X) act
  obtain ⟨w, hw, hinv⟩ :=
    U.exists_gradedPost_gradedMap_extClasses_eq lam hlam kap hkap i hi C
  have : IsIso (N.invarianceMap lam kap i rfl C : (Φ.pull h₀).obj _ ⟶ _) := by
    unfold AssociatorSystem.invarianceMap ExternalSystem.emap
    infer_instance
  -- the identity on the first factor
  let one (Z : M ((E.tensor.obj X).obj J)) (Y : M A) :
      ((E.ext _ A').obj ((Φ.pull (𝟙 _)).obj Z)).obj ((Φ.pull g).obj Y) ⟶
        ((E.ext _ A').obj Z).obj ((Φ.pull g).obj Y) :=
    ((E.ext _ A').map ((Φ.idMap _).app Z)).app _
  let η := Φ.compMap h₁ h₀ h hh
  refine ⟨η.app _ ≫ (Φ.pull h₁).map w ≫ E.theta _ g _ _ ≫ one _ _,
    η.app _ ≫ (Φ.pull h₁).map (N.invarianceMap lam kap i rfl C) ≫ E.theta _ g _ _ ≫ one _ _,
    inferInstance, inferInstance, fun x y => ?_⟩
  have := comp_preservesFiniteLimits (Φ.pull h₀) (Φ.pull h₁)
  have := comp_preservesFiniteColimits (Φ.pull h₀) (Φ.pull h₁)
  rw [← gradedPost_gradedPost, gradedMap_naturality η]
  refine (gradedPre_gradedPost _ _ _).trans ?_
  rw [gradedMap_comp, ← gradedPost_gradedPost, ← gradedMap_gradedPost, hinv,
    gradedMap_gradedPre, gradedPre_gradedPost, ← gradedPost_gradedPost, E.theta_extClasses,
    gradedPre_gradedPost, E.gradedPost_extClasses_left, gradedMap_naturality (Φ.idMap _),
    gradedMap_id, ← gradedPre_id (gradedMap (Φ.pull g) y), E.extClasses_gradedPre]
  simp only [gradedPre_gradedPre, gradedPre_id, ExternalSystem.emap,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end LanglandsSatake.PointProducts

end
