/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.JetCocycle
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows

/-!
# Invariance on products of classes

Let `i : act^* B ⟶ pr^* B` on `J × A` carry the classes moved along the action to those moved
along the projection, as it does for a module invariant with the cocycle of the action. Along
`(X × J) × A ⟶ X × (J × A)` followed by `1 × act`, the product of a class of `C` on `X` and a
class `y` of `B` is then moved to the product of the first class, moved along the projection of
`X × J`, and `y`.

## Main results

* `LanglandsSatake.ExternalSystem.pointBox_one_right`
* `LanglandsSatake.AssociatorSystem.actClasses_pointBox_of_invariance`
* `LanglandsSatake.PointProducts.actClasses_pointBox_of_invariance`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M}

namespace ExternalSystem

open PullbackSystem

variable (E : ExternalSystem Φ) {pt : V} {O : M pt} {P Q : V} {pP : P ⟶ pt} {pQ : Q ⟶ pt}
  {r : (E.tensor.obj P).obj Q ⟶ pt} {prP : (E.tensor.obj P).obj Q ⟶ P} (hP : prP ≫ pP = r)
  {ι : (Φ.pull r).obj O ⟶ ((E.ext P Q).obj ((Φ.pull pP).obj O)).obj ((Φ.pull pQ).obj O)}

/-- A product with one on the right is a class moved along the first projection. -/
theorem pointBox_one_right (kap : Φ.pull prP ⟶ (E.ext P Q).flip.obj ((Φ.pull pQ).obj O))
    (hkap : (Φ.compMap prP pP r hP).app O ≫ kap.app ((Φ.pull pP).obj O) = ι) {C : M P}
    (x : ∀ n, Ext.{w} ((Φ.pull pP).obj O) C n) :
    E.pointBox ι x (gradedOf (𝟙 ((Φ.pull pQ).obj O))) =
      Φ.actClasses O prP pP r hP (gradedOf (kap.app C)) x := by
  change gradedPre ι (gradedComp _ _) = gradedComp (gradedPre _ _) (gradedOf _)
  rw [gradedComp_gradedOf, gradedPre_gradedPost, gradedMap_naturality kap x, gradedPre_gradedPre,
    gradedMap_gradedOf, gradedComp_gradedOf, hkap, CategoryTheory.Functor.map_id]
  exact congrArg (gradedPre ι) (gradedPost_id _)

/-- Following a product by a map of the first factor. -/
theorem gradedPost_extClasses_left {A A' A'' : M P} {B B' : M Q} (x : ∀ i, Ext.{w} A A' i)
    (y : ∀ j, Ext.{w} B B' j) (f : A' ⟶ A'') :
    gradedPost (E.extClasses x y) (((E.ext P Q).map f).app B') =
      E.extClasses (gradedPost x f) y := by
  rw [extClasses, extClasses, gradedMap_gradedPost, ← gradedComp_gradedPost,
    gradedMap_naturality ((E.ext P Q).map f) y, gradedPost_gradedComp]
  rfl

end ExternalSystem

namespace AssociatorSystem

open PullbackSystem ExternalSystem

variable {E : ExternalSystem Φ} (N : AssociatorSystem E) {pt : V} {O : M pt} {X J A : V}
  {pX : X ⟶ pt} {pJ : J ⟶ pt}
  {pA : A ⟶ pt} {act prA : (E.tensor.obj J).obj A ⟶ A}
  {prX : (E.tensor.obj X).obj J ⟶ X}
  {pXA : (E.tensor.obj X).obj A ⟶ pt} {pJA : (E.tensor.obj J).obj A ⟶ pt}
  {pXJ : (E.tensor.obj X).obj J ⟶ pt}
  {pr : (E.tensor.obj X).obj ((E.tensor.obj J).obj A) ⟶ pt}
  {pl : (E.tensor.obj ((E.tensor.obj X).obj J)).obj A ⟶ pt}
  {hact : act ≫ pA = pJA} {hA : prA ≫ pA = pJA} {hX : prX ≫ pX = pXJ}
  {hN : N.assocV X J A ≫ pr = pl} {hf : E.tmap (𝟙 X) act ≫ pXA = pr}
  {ιXA : (Φ.pull pXA).obj O ⟶ ((E.ext X A).obj ((Φ.pull pX).obj O)).obj ((Φ.pull pA).obj O)}
  {ιJA : (Φ.pull pJA).obj O ⟶ ((E.ext J A).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pA).obj O)}
  {ιXJ : (Φ.pull pXJ).obj O ⟶ ((E.ext X J).obj ((Φ.pull pX).obj O)).obj ((Φ.pull pJ).obj O)}
  {ιr : (Φ.pull pr).obj O ⟶ ((E.ext X _).obj ((Φ.pull pX).obj O)).obj ((Φ.pull pJA).obj O)}
  {ιl : (Φ.pull pl).obj O ⟶ ((E.ext _ A).obj ((Φ.pull pXJ).obj O)).obj ((Φ.pull pA).obj O)}
  (hιact : (Φ.compMap (E.tmap (𝟙 X) act) pXA pr hf).app O ≫
      (Φ.pull (E.tmap (𝟙 X) act)).map ιXA ≫ E.theta (𝟙 X) act _ _ =
    ιr ≫ E.emap ((Φ.compMap (𝟙 X) pX pX (Category.id_comp pX)).app O)
      ((Φ.compMap act pA pJA hact).app O))
  (hιa : (Φ.compMap (N.assocV X J A) pr pl hN).app O ≫
      (Φ.pull (N.assocV X J A)).map (ιr ≫ E.emap (𝟙 _) ιJA) ≫ N.assocM _ _ _ =
    ιl ≫ E.emap ιXJ (𝟙 _))
  (lam : Φ.pull prA ≅ (E.ext J A).obj ((Φ.pull pJ).obj O))
  (hlam : (Φ.compMap prA pA pJA hA).app O ≫ lam.hom.app ((Φ.pull pA).obj O) = ιJA)
  (kap : Φ.pull prX ≅ (E.ext X J).flip.obj ((Φ.pull pJ).obj O))
  (hkap : (Φ.compMap prX pX pXJ hX).app O ≫ kap.hom.app ((Φ.pull pX).obj O) = ιXJ)
  {B : M A} (i : (Φ.pull act).obj B ⟶ (Φ.pull prA).obj B)
  (hi : ∀ y : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n,
    Φ.actClasses O act pA pJA hact (gradedOf i) y =
      Φ.actClasses O prA pA pJA hA (gradedOf (𝟙 ((Φ.pull prA).obj B))) y)
  {h : (E.tensor.obj ((E.tensor.obj X).obj J)).obj A ⟶ (E.tensor.obj X).obj A}
  (hh : N.assocV X J A ≫ E.tmap (𝟙 X) act = h) {hl : h ≫ pXA = pl}

/-- The isomorphism of the inverse image of `C ⊠ B` along `h` with `prX^* C ⊠ B`. -/
def invarianceMap (C : M X) :
    (Φ.pull h).obj (((E.ext X A).obj C).obj B) ⟶
      ((E.ext ((E.tensor.obj X).obj J) A).obj ((Φ.pull prX).obj C)).obj B :=
  (Φ.compMap (N.assocV X J A) (E.tmap (𝟙 X) act) h hh).app _ ≫
    (Φ.pull (N.assocV X J A)).map (E.theta (𝟙 X) act C B ≫
      E.emap ((Φ.idMap X).app C) (i ≫ lam.hom.app B)) ≫
    N.assocM C _ B ≫ ((E.ext _ A).map (kap.inv.app C)).app B

include hιact hιa hlam hkap hi in
/-- **Invariance on products of classes.** -/
theorem actClasses_pointBox_of_invariance {C : M X}
    (x : ∀ n, Ext.{w} ((Φ.pull pX).obj O) C n) (y : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) :
    Φ.actClasses O h pXA pl hl (gradedOf (N.invarianceMap lam kap i hh C))
        (E.pointBox ιXA x y) =
      E.pointBox ιl (Φ.actClasses O prX pX pXJ hX (gradedOf (𝟙 ((Φ.pull prX).obj C))) x) y := by
  have hpost : ∀ {S : V} {Z Y Y' : M S} (f : Z ⟶ Y) (g : Y ⟶ Y'),
      gradedPost (gradedOf f) g = gradedOf (f ≫ g) := fun f g => by
    rw [← gradedComp_gradedOf, gradedOf_gradedComp, gradedPre_gradedOf]
  have hJ : Φ.actClasses O act pA pJA hact (gradedOf (i ≫ lam.hom.app B)) y =
      E.pointBox ιJA (gradedOf (𝟙 _)) y := by
    rw [E.pointBox_one_eq_actClasses lam hA hlam, ← hpost, ←
      Φ.gradedPost_actClasses, hi, Φ.gradedPost_actClasses, hpost, Category.id_comp]
  have h₁ : Φ.actClasses O (E.tmap (𝟙 X) act) pXA pr hf
      (gradedOf (E.theta (𝟙 X) act C B ≫ E.emap ((Φ.idMap X).app C) (i ≫ lam.hom.app B)))
      (E.pointBox ιXA x y) = E.pointBox ιr x (E.pointBox ιJA (gradedOf (𝟙 _)) y) := by
    rw [← hJ, ← E.actClasses_pointBox_right hact hf ιXA ιr hιact, E.extClasses_gradedOf,
      gradedPre_gradedOf]
  have h₂ := N.actClasses_assocM_pointBox (h := hN) ιXJ ιJA ιl ιr hιa x (gradedOf (𝟙 _)) y
  rw [← h₁, E.pointBox_one_right hX kap.hom hkap x] at h₂
  rw [Φ.actClasses_actClasses O hf (h' := hN) hh hl, gradedMap_gradedOf, gradedPre_gradedOf,
    gradedOf_gradedComp, gradedPre_gradedOf] at h₂
  have h₃ := congrArg (fun z => gradedPost z (((E.ext _ A).map (kap.inv.app C)).app B)) h₂
  simp only [Φ.gradedPost_actClasses, hpost, Category.assoc] at h₃
  refine h₃.trans ?_
  change gradedPost (gradedPre ιl _) _ = gradedPre ιl _
  rw [gradedPre_gradedPost, E.gradedPost_extClasses_left, Φ.gradedPost_actClasses,
    hpost, Iso.hom_inv_id_app]

end AssociatorSystem

namespace PointProducts

open PullbackSystem ExternalSystem

variable {E : ExternalSystem Φ} {N : AssociatorSystem E} (U : PointProducts N) {X J A : V}
  {act prA : (E.tensor.obj J).obj A ⟶ A} {prX : (E.tensor.obj X).obj J ⟶ X}
  (lam : Φ.pull prA ≅ (E.ext J A).obj ((Φ.pull (U.terminal.from J)).obj U.O))
  (hlam : (Φ.compMap prA (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
    (U.terminal.hom_ext _ _)).app U.O ≫
    lam.hom.app _ = U.iota J A)
  (kap : Φ.pull prX ≅ (E.ext X J).flip.obj ((Φ.pull (U.terminal.from J)).obj U.O))
  (hkap : (Φ.compMap prX (U.terminal.from X) (U.terminal.from ((E.tensor.obj X).obj J))
    (U.terminal.hom_ext _ _)).app U.O ≫
    kap.hom.app _ = U.iota X J)
  {B : M A} (i : (Φ.pull act).obj B ⟶ (Φ.pull prA).obj B)
  (hi : ∀ y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n,
    Φ.actClasses U.O act (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
        (U.terminal.hom_ext _ _) (gradedOf i) y =
      Φ.actClasses U.O prA (U.terminal.from A) _ (U.terminal.hom_ext _ _)
        (gradedOf (𝟙 ((Φ.pull prA).obj B))) y)

include hlam hkap hi in
/-- **Invariance on products of classes out of the point.** -/
theorem actClasses_pointBox_of_invariance {C : M X}
    (x : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from X)).obj U.O) C n)
    (y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n) :
    Φ.actClasses U.O (N.assocV X J A ≫ E.tmap (𝟙 X) act) (U.terminal.from _) (U.terminal.from _)
        (U.terminal.hom_ext _ _) (gradedOf (N.invarianceMap lam kap i rfl C))
        (E.pointBox (U.iota X A) x y) =
      E.pointBox (U.iota _ A) (Φ.actClasses U.O prX (U.terminal.from X) (U.terminal.from _)
        (U.terminal.hom_ext _ _) (gradedOf (𝟙 ((Φ.pull prX).obj C))) x) y :=
  N.actClasses_pointBox_of_invariance (hN := U.terminal.hom_ext _ _)
    (hf := U.terminal.hom_ext _ _) (U.iota_theta (𝟙 X) act) (U.iota_assoc X J A) lam hlam kap hkap
    i hi rfl x y

end PointProducts

end LanglandsSatake

end
