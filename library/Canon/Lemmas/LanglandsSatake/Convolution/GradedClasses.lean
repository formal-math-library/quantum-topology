import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp

/-!
# The category of graded classes over a system of exact inverse images

For spaces with categories of modules and exact inverse images, compatible with composition, an
object is a space with a module and a map from `(W, Z)` to `(P, K)` is a map `μ : P ⟶ W` with an
even family of classes `μ^* Z → K`; they compose by pulling back and multiplying.

## Main definitions

* `LanglandsSatake.PullbackSystem`, `LanglandsSatake.PullbackSystem.Classes`.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

/-- Exact inverse images along the maps of a category of spaces, compatible with composition. -/
structure PullbackSystem {V : Type u'} [Category.{v'} V] (M : V → Type u)
    [∀ P, Category.{v} (M P)] [∀ P, Abelian (M P)] where
  /-- The inverse image. -/
  pull {P W : V} (f : P ⟶ W) : M W ⥤ M P
  additive {P W : V} (f : P ⟶ W) : (pull f).Additive
  preservesFiniteLimits {P W : V} (f : P ⟶ W) : PreservesFiniteLimits (pull f)
  preservesFiniteColimits {P W : V} (f : P ⟶ W) : PreservesFiniteColimits (pull f)
  /-- The comparison for a composite. -/
  compMap {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) :
    pull h ⟶ pull f ⋙ pull g
  /-- The comparison for an identity. -/
  idMap (P : V) : pull (𝟙 P) ⟶ 𝟭 (M P)
  compMap_assoc {R Q P W : V} (r : R ⟶ Q) (s : Q ⟶ P) (t : P ⟶ W) {rs : R ⟶ P} {st : Q ⟶ W}
    {rst : R ⟶ W} (e₁ : r ≫ s = rs) (e₂ : s ≫ t = st) (e₃ : rs ≫ t = rst) (e₄ : r ≫ st = rst)
    (Z : M W) :
    (compMap rs t rst e₃).app Z ≫ (compMap r s rs e₁).app ((pull t).obj Z) =
      (compMap r st rst e₄).app Z ≫ (pull r).map ((compMap s t st e₂).app Z)
  idMap_left {P W : V} (f : P ⟶ W) {h : P ⟶ W} (e : 𝟙 P ≫ f = h) (Z : M W) :
    (compMap (𝟙 P) f h e).app Z ≫ (idMap P).app ((pull f).obj Z) =
      eqToHom (by subst e; simp)
  idMap_right {P W : V} (f : P ⟶ W) {h : P ⟶ W} (e : f ≫ 𝟙 W = h) (Z : M W) :
    (compMap f (𝟙 W) h e).app Z ≫ (pull f).map ((idMap W).app Z) =
      eqToHom (by subst e; simp)

namespace PullbackSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] (Φ : PullbackSystem M)

instance {P W : V} (f : P ⟶ W) : (Φ.pull f).Additive := Φ.additive f

instance {P W : V} (f : P ⟶ W) : PreservesFiniteLimits (Φ.pull f) := Φ.preservesFiniteLimits f

instance {P W : V} (f : P ⟶ W) : PreservesFiniteColimits (Φ.pull f) := Φ.preservesFiniteColimits f

theorem compMap_congr {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) {h h' : Q ⟶ W} (e : g ≫ f = h)
    (e' : g ≫ f = h') (Z : M W) :
    (Φ.compMap g f h e).app Z = eqToHom (by rw [← e, e']) ≫ (Φ.compMap g f h' e').app Z := by
  subst e e'
  simp

/-- A space with a module. -/
@[nolint unusedArguments]
structure Classes (Φ : PullbackSystem M) where
  /-- The space. -/
  space : V
  /-- The module. -/
  module : M space

namespace Classes

variable {Φ} [∀ P, HasExt.{w} (M P)]

/-- A map of spaces with an even family of classes. -/
structure Hom (X Y : Φ.Classes) where
  /-- The map of spaces. -/
  base : Y.space ⟶ X.space
  /-- The classes. -/
  cls : ∀ n, Ext ((Φ.pull base).obj X.module) Y.module n
  even : IsEven cls

theorem Hom.ext' {X Y : Φ.Classes} {f g : Hom X Y} (h : f.base = g.base)
    (hc : f.cls = gradedPre (eqToHom (by rw [h])) g.cls) : f = g := by
  obtain ⟨a, x, hx⟩ := f
  obtain ⟨b, y, hy⟩ := g
  obtain rfl : a = b := h
  obtain rfl : x = y := by simpa [gradedPre_id] using hc
  rfl

/-- The identity: the identity of the space with the comparison. -/
@[simps]
def Hom.identity (X : Φ.Classes) : Hom X X where
  base := 𝟙 X.space
  cls := gradedOf ((Φ.idMap X.space).app X.module)
  even := isEven_gradedOf _

/-- The composite: the composite of the maps with the product of the classes pulled back. -/
@[simps]
def Hom.comp {X Y Z : Φ.Classes} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := g.base ≫ f.base
  cls := gradedComp (gradedPre ((Φ.compMap g.base f.base _ rfl).app X.module)
    (gradedMap (Φ.pull g.base) f.cls)) g.cls
  even := ((f.even.gradedMap _).gradedPre _).gradedComp g.even

theorem Hom.identity_comp {X Y : Φ.Classes} (f : Hom X Y) : (Hom.identity X).comp f = f :=
  Hom.ext' (by simp only [Hom.comp_base, Hom.identity_base, Category.comp_id]) <| by
    change gradedComp (gradedPre ((Φ.compMap f.base (𝟙 X.space) _ rfl).app X.module)
      (gradedMap (Φ.pull f.base) (gradedOf ((Φ.idMap X.space).app X.module)))) f.cls = _
    simp only [gradedMap_gradedOf, gradedPre_gradedComp, gradedOf_gradedComp, gradedPre_gradedPre]
    rw [Φ.idMap_right f.base rfl X.module]
    rfl

variable [∀ P, EnoughInjectives (M P)]

theorem Hom.comp_identity {X Y : Φ.Classes} (f : Hom X Y) : f.comp (Hom.identity Y) = f :=
  Hom.ext' (by simp only [Hom.comp_base, Hom.identity_base, Category.id_comp]) <| by
    change gradedComp (gradedPre ((Φ.compMap (𝟙 Y.space) f.base _ rfl).app X.module)
      (gradedMap (Φ.pull (𝟙 Y.space)) f.cls)) (gradedOf ((Φ.idMap Y.space).app Y.module)) = _
    rw [gradedComp_gradedOf, gradedPre_gradedPost, gradedMap_naturality (Φ.idMap Y.space) f.cls,
      gradedPre_gradedPre,
      Φ.idMap_left f.base rfl X.module]
    exact congrArg _ (gradedMap_id _)

theorem cls_assoc {W P Q R : V} (t : P ⟶ W) (s : Q ⟶ P) (r : R ⟶ Q) {Z : M W} {A : M P}
    {B : M Q} {D : M R} (x : ∀ n, Ext ((Φ.pull t).obj Z) A n)
    (y : ∀ n, Ext ((Φ.pull s).obj A) B n) (z : ∀ n, Ext ((Φ.pull r).obj B) D n) :
    gradedComp (gradedPre ((Φ.compMap r (s ≫ t) _ rfl).app Z)
        (gradedMap (Φ.pull r) (gradedComp (gradedPre ((Φ.compMap s t _ rfl).app Z)
          (gradedMap (Φ.pull s) x)) y))) z =
      gradedPre (eqToHom (by rw [Category.assoc]))
        (gradedComp (gradedPre ((Φ.compMap (r ≫ s) t _ rfl).app Z)
          (gradedMap (Φ.pull (r ≫ s)) x))
            (gradedComp (gradedPre ((Φ.compMap r s _ rfl).app A) (gradedMap (Φ.pull r) y)) z)) := by
  simp only [gradedMap_gradedComp, gradedMap_gradedPre, gradedPre_gradedComp, gradedComp_assoc,
    gradedPre_gradedPre]
  conv_rhs =>
    rw [← gradedPost_gradedComp (gradedMap (Φ.pull (r ≫ s)) x),
      gradedMap_triangle (Φ.pull s) (Φ.pull r) (Φ.compMap r s _ rfl) x, gradedPre_gradedComp,
      gradedPre_gradedPre]
  congr 1
  rw [Φ.compMap_congr (r ≫ s) t rfl (Category.assoc r s t) Z, ← Category.assoc (eqToHom _),
    eqToHom_trans, eqToHom_refl, Category.id_comp,
      Φ.compMap_assoc r s t rfl rfl (Category.assoc r s t) rfl Z]

theorem Hom.comp_assoc {X Y Z T : Φ.Classes} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext' (by simp only [Hom.comp_base, Category.assoc])
    (cls_assoc f.base g.base h.base f.cls g.cls h.cls)

instance category : Category (Φ.Classes) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.comp
  id_comp := Hom.identity_comp
  comp_id := Hom.comp_identity
  assoc := Hom.comp_assoc

end Classes

end PullbackSystem

end LanglandsSatake
