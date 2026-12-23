/-
Linear strict 2-categories from whiskerings with heterogeneous laws.
-/
import Canon.HigherFusion.FusionTwo.Classification.GrayCat

/-!
# Linear strict 2-categories from whiskerings

A linear strict 2-category is given by categories of 1-morphisms, a strictly associative and unital
composition of 1-morphisms and two whiskerings.  The laws that involve associativity of composition
are heterogeneous equalities of 2-morphisms, so that no associators have to be handled.

* `FurtherProofs.GrayCategories.TwoCatCore k`: the data and their laws.
* `FurtherProofs.GrayCategories.TwoCatCore.toTwoCat`: the linear strict 2-category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

/-- A linear strict 2-category given by its whiskerings. -/
structure TwoCatCore (k : Type w) [Field k] where
  /-- The objects. -/
  Obj : Type u
  /-- The 1-morphisms. -/
  Hom : Obj → Obj → Type u
  /-- The 2-morphisms. -/
  [category (x y : Obj) : Category.{u} (Hom x y)]
  /-- The 2-morphisms are added. -/
  [preadditive (x y : Obj) : Preadditive (Hom x y)]
  /-- The 2-morphisms are multiplied by scalars. -/
  [linear (x y : Obj) : Linear k (Hom x y)]
  /-- The spaces of 2-morphisms are finite-dimensional. -/
  homFinite (x y : Obj) : Linear.HomFinite k (Hom x y)
  /-- The identities. -/
  one (x : Obj) : Hom x x
  /-- The composition of 1-morphisms. -/
  mul {x y z : Obj} : Hom x y → Hom y z → Hom x z
  /-- Identities are left units. -/
  one_mul {x y : Obj} (f : Hom x y) : mul (one x) f = f
  /-- Identities are right units. -/
  mul_one {x y : Obj} (f : Hom x y) : mul f (one y) = f
  /-- Composition is associative. -/
  mul_assoc {x y z t : Obj} (f : Hom x y) (g : Hom y z) (h : Hom z t) :
    mul (mul f g) h = mul f (mul g h)
  /-- The whiskering on the left. -/
  left {x y z : Obj} (f : Hom x y) {g g' : Hom y z} (κ : g ⟶ g') : mul f g ⟶ mul f g'
  /-- The whiskering on the right. -/
  right {x y z : Obj} {f f' : Hom x y} (θ : f ⟶ f') (g : Hom y z) : mul f g ⟶ mul f' g
  /-- Whiskering on the left preserves identities. -/
  left_id {x y z : Obj} (f : Hom x y) (g : Hom y z) : left f (𝟙 g) = 𝟙 (mul f g)
  /-- Whiskering on the left preserves composition. -/
  left_comp {x y z : Obj} (f : Hom x y) {g g' g'' : Hom y z} (κ : g ⟶ g') (κ' : g' ⟶ g'') :
    left f (κ ≫ κ') = left f κ ≫ left f κ'
  /-- Whiskering on the right preserves identities. -/
  right_id {x y z : Obj} (f : Hom x y) (g : Hom y z) : right (𝟙 f) g = 𝟙 (mul f g)
  /-- Whiskering on the right preserves composition. -/
  right_comp {x y z : Obj} {f f' f'' : Hom x y} (θ : f ⟶ f') (θ' : f' ⟶ f'') (g : Hom y z) :
    right (θ ≫ θ') g = right θ g ≫ right θ' g
  /-- Whiskering on the left is additive. -/
  left_add {x y z : Obj} (f : Hom x y) {g g' : Hom y z} (κ κ' : g ⟶ g') :
    left f (κ + κ') = left f κ + left f κ'
  /-- Whiskering on the left is homogeneous. -/
  left_smul {x y z : Obj} (f : Hom x y) {g g' : Hom y z} (c : k) (κ : g ⟶ g') :
    left f (c • κ) = c • left f κ
  /-- Whiskering on the right is additive. -/
  right_add {x y z : Obj} {f f' : Hom x y} (θ θ' : f ⟶ f') (g : Hom y z) :
    right (θ + θ') g = right θ g + right θ' g
  /-- Whiskering on the right is homogeneous. -/
  right_smul {x y z : Obj} {f f' : Hom x y} (c : k) (θ : f ⟶ f') (g : Hom y z) :
    right (c • θ) g = c • right θ g
  /-- Two 2-morphisms side by side may be composed in either order. -/
  exchange {x y z : Obj} {f f' : Hom x y} {g g' : Hom y z} (θ : f ⟶ f') (κ : g ⟶ g') :
    left f κ ≫ right θ g' = right θ g ≫ left f' κ
  /-- Whiskering with an identity on the left changes nothing. -/
  one_left {x y : Obj} {f f' : Hom x y} (θ : f ⟶ f') : left (one x) θ ≍ θ
  /-- Whiskering with an identity on the right changes nothing. -/
  right_one {x y : Obj} {f f' : Hom x y} (θ : f ⟶ f') : right θ (one y) ≍ θ
  /-- Whiskering on the left with a composite. -/
  mul_left {x y z t : Obj} (f : Hom x y) (g : Hom y z) {h h' : Hom z t} (κ : h ⟶ h') :
    left (mul f g) κ ≍ left f (left g κ)
  /-- Whiskering on the right with a composite. -/
  right_mul {x y z t : Obj} {f f' : Hom x y} (θ : f ⟶ f') (g : Hom y z) (h : Hom z t) :
    right θ (mul g h) ≍ right (right θ g) h
  /-- The two whiskerings commute. -/
  left_right {x y z t : Obj} (f : Hom x y) {g g' : Hom y z} (κ : g ⟶ g') (h : Hom z t) :
    right (left f κ) h ≍ left f (right κ h)

namespace TwoCatCore

variable {k : Type w} [Field k] (B : TwoCatCore.{w, u} k)

instance (x y : B.Obj) : Category.{u} (B.Hom x y) := B.category x y

instance (x y : B.Obj) : Preadditive (B.Hom x y) := B.preadditive x y

instance (x y : B.Obj) : Linear k (B.Hom x y) := B.linear x y

/-- A 2-morphism with its ends. -/
structure Total where
  /-- The first object. -/
  src : B.Obj
  /-- The second object. -/
  tgt : B.Obj
  /-- The source. -/
  dom : B.Hom src tgt
  /-- The target. -/
  cod : B.Hom src tgt
  /-- The 2-morphism. -/
  hom : dom ⟶ cod

/-- A 2-morphism together with its ends. -/
abbrev total {x y : B.Obj} {f g : B.Hom x y} (θ : f ⟶ g) : B.Total := ⟨x, y, f, g, θ⟩

variable {x y z t : B.Obj}

/-- Whiskering a cast on the left gives a cast. -/
theorem left_eqToHom (f : B.Hom x y) {g g' : B.Hom y z} (h : g = g') :
    B.left f (eqToHom h) = eqToHom (congrArg (B.mul f) h) := by
  subst h
  exact B.left_id f g

/-- Whiskering a cast on the right gives a cast. -/
theorem right_eqToHom {f f' : B.Hom x y} (h : f = f') (g : B.Hom y z) :
    B.right (eqToHom h) g = eqToHom (congrArg (B.mul · g) h) := by
  subst h
  exact B.right_id f g

/-- A heterogeneous equality of 2-morphisms as an equality with casts. -/
theorem eq_cast_of_heq {x y : B.Obj} {f f' g g' : B.Hom x y} {θ : f ⟶ f'} {κ : g ⟶ g'} (hf : f = g)
    (hg : f' = g') (h : θ ≍ κ) : θ = eqToHom hf ≫ κ ≫ eqToHom hg.symm :=
  (conj_eqToHom_iff_heq _ _ hf hg).2 h

/-- The bicategory. -/
instance bicategory : Bicategory.{u, u} B.Obj where
  Hom := B.Hom
  id := B.one
  comp := B.mul
  homCategory := B.category
  whiskerLeft f _ _ κ := B.left f κ
  whiskerRight θ g := B.right θ g
  associator f g h := eqToIso (B.mul_assoc f g h)
  leftUnitor f := eqToIso (B.one_mul f)
  rightUnitor f := eqToIso (B.mul_one f)
  whiskerLeft_id := B.left_id
  whiskerLeft_comp f _ _ _ κ κ' := B.left_comp f κ κ'
  id_whiskerLeft θ := B.eq_cast_of_heq (B.one_mul _) (B.one_mul _) (B.one_left θ)
  comp_whiskerLeft f g _ _ κ := B.eq_cast_of_heq (B.mul_assoc _ _ _) (B.mul_assoc _ _ _)
    (B.mul_left f g κ)
  id_whiskerRight := B.right_id
  comp_whiskerRight θ θ' g := B.right_comp θ θ' g
  whiskerRight_id θ := B.eq_cast_of_heq (B.mul_one _) (B.mul_one _) (B.right_one θ)
  whiskerRight_comp θ g h := B.eq_cast_of_heq (B.mul_assoc _ _ _).symm (B.mul_assoc _ _ _).symm
    (B.right_mul θ g h)
  whisker_assoc f _ _ κ h := B.eq_cast_of_heq (B.mul_assoc _ _ _) (B.mul_assoc _ _ _)
    (B.left_right f κ h)
  whisker_exchange θ κ := B.exchange θ κ
  pentagon f g h l := by
    simp only [eqToIso.hom, B.left_eqToHom, B.right_eqToHom, eqToHom_trans]
  triangle f g := by
    simp only [eqToIso.hom, B.left_eqToHom, B.right_eqToHom, eqToHom_trans]

instance (x y : B.Obj) : Preadditive (x ⟶ y) := B.preadditive x y

instance (x y : B.Obj) : Linear k (x ⟶ y) := B.linear x y

/-- The linear strict 2-category. -/
def toTwoCat : LinearTwoCat.{w, u} k where
  Obj := B.Obj
  bicategory := B.bicategory
  strict :=
    { id_comp := B.one_mul
      comp_id := B.mul_one
      assoc := B.mul_assoc }
  preadditive := B.preadditive
  linear := B.linear
  locallyLinear :=
    { homFinite := B.homFinite
      whiskerLeft_add := B.left_add
      whiskerLeft_smul := B.left_smul
      add_whiskerRight := B.right_add
      smul_whiskerRight := B.right_smul }

end TwoCatCore

end FurtherProofs.GrayCategories
