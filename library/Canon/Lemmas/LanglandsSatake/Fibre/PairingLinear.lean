import Canon.Lemmas.LanglandsSatake.Fibre.PairingClasses
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The classes of pairings are linear

When the categories of modules and the inverse images are linear, moving classes along a map with
classes is linear, and when the external product is linear in each variable the product of classes
is bilinear; so the products of lifts are linear maps on tensor products.

## Main definitions

* `LanglandsSatake.PullbackSystem.actClassesLinear`
* `LanglandsSatake.ExternalSystem.pointBoxLinear`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct

namespace LanglandsSatake

section Graded

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasExt.{w} C] {A B D : C}

theorem gradedComp_add (x : ∀ i, Ext A B i) (y y' : ∀ j, Ext B D j) :
    gradedComp x (y + y') = gradedComp x y + gradedComp x y' := by
  funext n
  simp [gradedComp, Finset.sum_add_distrib]

theorem add_gradedComp (x x' : ∀ i, Ext A B i) (y : ∀ j, Ext B D j) :
    gradedComp (x + x') y = gradedComp x y + gradedComp x' y := by
  funext n
  simp [gradedComp, Finset.sum_add_distrib]

theorem gradedComp_smul (r : R) (x : ∀ i, Ext A B i) (y : ∀ j, Ext B D j) :
    gradedComp x (r • y) = r • gradedComp x y := by
  funext n
  simp [gradedComp, Finset.smul_sum]

theorem smul_gradedComp (r : R) (x : ∀ i, Ext A B i) (y : ∀ j, Ext B D j) :
    gradedComp (r • x) y = r • gradedComp x y := by
  funext n
  simp [gradedComp, Finset.smul_sum]

theorem gradedPre_add (g : A ⟶ B) (y y' : ∀ j, Ext B D j) :
    gradedPre g (y + y') = gradedPre g y + gradedPre g y' := by
  funext n
  simp [gradedPre]

theorem gradedPre_smul (r : R) (g : A ⟶ B) (y : ∀ j, Ext B D j) :
    gradedPre g (r • y) = r • gradedPre g y := by
  funext n
  simp [gradedPre]

variable {D' : Type*} [Category D'] [Abelian D'] [HasExt.{w} D'] [Linear R D'] (F : C ⥤ D')
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [Linear R C] [Linear R D'] in
theorem gradedMap_add (x y : ∀ i, Ext A B i) :
    gradedMap F (x + y) = gradedMap F x + gradedMap F y := by
  funext n
  simp [gradedMap, Ext.mapExactFunctor_add]

theorem gradedMap_smul [F.Linear R] (r : R) (x : ∀ i, Ext A B i) :
    gradedMap F (r • x) = r • gradedMap F x := by
  funext n
  simp [gradedMap, Functor.mapExactFunctor_smul]

end Graded

variable {R : Type*} [CommRing R] {V : Type u'} [Category.{v'} V] {M : V → Type u}
  [∀ P, Category.{v} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, Linear R (M P)]
  {Φ : PullbackSystem M}

namespace PullbackSystem

variable [∀ {P W : V} (f : P ⟶ W), Functor.Linear R (Φ.pull f)] {pt P W : V} (O : M pt)
  (μ : P ⟶ W) (q : W ⟶ pt) (p : P ⟶ pt) (h : μ ≫ q = p) {Z : M W} {K : M P}

variable (R) in
/-- Moving classes along a map with classes, as a linear map. -/
def actClassesLinear (c : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) K n) :
    (∀ n, Ext.{w} ((Φ.pull q).obj O) Z n) →ₗ[R] ∀ n, Ext.{w} ((Φ.pull p).obj O) K n where
  toFun := Φ.actClasses O μ q p h c
  map_add' x y := by
    change gradedComp (gradedPre _ (gradedMap (Φ.pull μ) (x + y))) c =
      gradedComp (gradedPre _ (gradedMap (Φ.pull μ) x)) c +
        gradedComp (gradedPre _ (gradedMap (Φ.pull μ) y)) c
    rw [gradedMap_add, gradedPre_add, add_gradedComp]
  map_smul' r x := by
    change gradedComp (gradedPre _ (gradedMap (Φ.pull μ) (r • x))) c =
      r • gradedComp (gradedPre _ (gradedMap (Φ.pull μ) x)) c
    rw [gradedMap_smul, gradedPre_smul, smul_gradedComp]

theorem actClassesLinear_apply (c : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) K n)
    (x : ∀ n, Ext.{w} ((Φ.pull q).obj O) Z n) :
    Φ.actClassesLinear R O μ q p h c x = Φ.actClasses O μ q p h c x :=
  rfl

end PullbackSystem

namespace ExternalSystem

variable (E : ExternalSystem Φ)
  [∀ {P Q : V} (A : M P), Functor.Linear R ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear R ((E.ext P Q).flip.obj B)]
  {pt : V} {O : M pt} {P Q : V} {p : P ⟶ pt} {q : Q ⟶ pt} {r : (E.tensor.obj P).obj Q ⟶ pt}
  (ι : (Φ.pull r).obj O ⟶ ((E.ext P Q).obj ((Φ.pull p).obj O)).obj ((Φ.pull q).obj O))
  {A : M P} {B : M Q}

variable (R A B) in
/-- The product of classes, as a bilinear map. -/
def pointBoxLinear : (∀ n, Ext.{w} ((Φ.pull p).obj O) A n) →ₗ[R]
    (∀ n, Ext.{w} ((Φ.pull q).obj O) B n) →ₗ[R]
      ∀ n, Ext.{w} ((Φ.pull r).obj O) (((E.ext P Q).obj A).obj B) n :=
  LinearMap.mk₂ R (fun x y => E.pointBox ι x y)
    (fun x x' y => by
      change gradedPre ι (E.extClasses (x + x') y) =
        gradedPre ι (E.extClasses x y) + gradedPre ι (E.extClasses x' y)
      simp [extClasses, gradedMap_add, add_gradedComp, gradedPre_add])
    (fun c x y => by
      change gradedPre ι (E.extClasses (c • x) y) = c • gradedPre ι (E.extClasses x y)
      simp [extClasses, gradedMap_smul, smul_gradedComp, gradedPre_smul])
    (fun x y y' => by
      change gradedPre ι (E.extClasses x (y + y')) =
        gradedPre ι (E.extClasses x y) + gradedPre ι (E.extClasses x y')
      simp [extClasses, gradedMap_add, gradedComp_add, gradedPre_add])
    fun c x y => by
      change gradedPre ι (E.extClasses x (c • y)) = c • gradedPre ι (E.extClasses x y)
      simp [extClasses, gradedMap_smul, gradedComp_smul, gradedPre_smul]

theorem pointBoxLinear_apply (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) A n)
    (y : ∀ n, Ext.{w} ((Φ.pull q).obj O) B n) :
    E.pointBoxLinear R ι A B x y = E.pointBox ι x y :=
  rfl

theorem lift_pointBoxLinear_tmul (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) A n)
    (y : ∀ n, Ext.{w} ((Φ.pull q).obj O) B n) :
    TensorProduct.lift (E.pointBoxLinear R ι A B) (x ⊗ₜ[R] y) = E.pointBox ι x y :=
  rfl

end ExternalSystem

end LanglandsSatake
