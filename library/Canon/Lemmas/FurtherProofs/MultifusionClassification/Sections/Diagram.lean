import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.FurtherProofs.UniversalMonoid.Cells

/-!
# Diagrams of linear strict 2-categories

A diagram of linear strict 2-categories and strict 2-functors over a small category, and the action
of its 2-functors on 1- and 2-morphisms.

## Main definitions

* `TwoDiagram k P`: diagrams whose 2-functors are faithful on 2-morphisms;
* `TwoDiagram.act`, `TwoDiagram.act₂`: the images of 1- and 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells

section Monoid

variable {M : Type*} [Monoid M] {a b c d : M}

theorem mul_mul_eq (h : a * b = c * d) (x : M) : a * (b * x) = c * (d * x) := by
  rw [← mul_assoc, h, mul_assoc]

theorem mul_swap {a' b' : M} (h : a * c = d * a') (ha : b * a = 1) (ha' : a' * b' = 1) :
    b * d = c * b' := by
  rw [← mul_one d, ← ha', ← mul_assoc d, ← h, mul_assoc, ← mul_assoc b, ha, one_mul]

theorem mul_left_cancel_of (h : d * c = 1) (e : c * a = c * b) : a = b := by
  rw [← one_mul a, ← h, mul_assoc, e, ← mul_assoc, h, one_mul]

theorem mul_right_cancel_of (h : c * d = 1) (e : a * c = b * c) : a = b := by
  rw [← mul_one a, ← h, ← mul_assoc, e, mul_assoc, h, mul_one]

end Monoid

theorem zero_whiskerRight {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {a b c : B}
    (f g : a ⟶ b) (h : b ⟶ c) : (0 : f ⟶ g) ▷ h = 0 := by
  simpa using LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : f ⟶ g) h

theorem whiskerLeft_zero {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {a b c : B}
    (f : a ⟶ b) (g h : b ⟶ c) : f ◁ (0 : g ⟶ h) = 0 := by
  simpa using LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : g ⟶ h)

variable (k : Type w) [Field k] (P : Type u) [SmallCategory P]

/-- A diagram of linear strict 2-categories and strict 2-functors over a small category. -/
structure TwoDiagram where
  /-- The 2-categories. -/
  cat (p : P) : LinearTwoCat.{w, u} k
  /-- The maps of objects. -/
  onObj {p q : P} (u : p ⟶ q) : cat p → cat q
  /-- The 2-functors. -/
  fn {p q : P} (u : p ⟶ q) : LinearTwoFun (cat p) (cat q) (onObj u)
  /-- They are faithful on 2-morphisms. -/
  faithful {p q : P} (u : p ⟶ q) (a b : cat p) : ((fn u).map a b).Faithful
  /-- Identities act trivially on objects. -/
  onObj_id (p : P) (a : cat p) : onObj (𝟙 p) a = a
  /-- Composites act one after the other on objects. -/
  onObj_comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (a : cat p) :
    onObj (u ≫ v) a = onObj v (onObj u a)
  /-- Identities act trivially. -/
  fn_id (p : P) (a b : cat p) : HEq ((fn (𝟙 p)).map a b) (𝟭 (a ⟶ b))
  /-- Composites act one after the other. -/
  fn_comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (a b : cat p) :
    HEq ((fn (u ≫ v)).map a b) ((fn u).map a b ⋙ (fn v).map _ _)

namespace TwoDiagram

variable {k P} (D : TwoDiagram k P) {p q r : P} (u : p ⟶ q) (v : q ⟶ r)

/-- The image of a 1-morphism. -/
def act {a b : D.cat p} (f : a ⟶ b) : D.onObj u a ⟶ D.onObj u b := ((D.fn u).map a b).obj f

/-- The image of a 2-morphism. -/
def act₂ {a b : D.cat p} {f g : a ⟶ b} (η : f ⟶ g) : D.act u f ⟶ D.act u g :=
  ((D.fn u).map a b).map η

variable {a b c : D.cat p}

theorem act_id (a : D.cat p) : D.act u (𝟙 a) = 𝟙 (D.onObj u a) := (D.fn u).map_id a

theorem act_comp (f : a ⟶ b) (g : b ⟶ c) : D.act u (f ≫ g) = D.act u f ≫ D.act u g :=
  (D.fn u).map_comp f g

theorem act_eqToHom (h : a = b) :
    D.act u (eqToHom h) = eqToHom (congrArg (D.onObj u) h) := by
  subst h; exact D.act_id u a

theorem act₂_id (f : a ⟶ b) : D.act₂ u (𝟙 f) = 𝟙 (D.act u f) := CategoryTheory.Functor.map_id _ _

theorem act₂_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    D.act₂ u (η ≫ θ) = D.act₂ u η ≫ D.act₂ u θ := CategoryTheory.Functor.map_comp _ _ _

theorem act₂_add {f g : a ⟶ b} (η θ : f ⟶ g) : D.act₂ u (η + θ) = D.act₂ u η + D.act₂ u θ :=
  have := ((D.fn u).linear a b).1
  CategoryTheory.Functor.map_add _

theorem act₂_zero (f g : a ⟶ b) : D.act₂ u (0 : f ⟶ g) = 0 :=
  have := ((D.fn u).linear a b).1
  CategoryTheory.Functor.map_zero _ _ _

theorem act₂_smul {f g : a ⟶ b} (c : k) (η : f ⟶ g) : D.act₂ u (c • η) = c • D.act₂ u η :=
  have := ((D.fn u).linear a b).2
  CategoryTheory.Functor.map_smul _ _ _

theorem act₂_injective {f g : a ⟶ b} : Function.Injective (D.act₂ u : (f ⟶ g) → _) :=
  have := D.faithful u a b
  ((D.fn u).map a b).map_injective

/-- The image of an invertible 2-morphism. -/
def act₂Iso {f g : a ⟶ b} (η : f ≅ g) : D.act u f ≅ D.act u g := ((D.fn u).map a b).mapIso η

theorem cell_act₂_eqToHom {f g : a ⟶ b} (h : f = g) : cell (D.act₂ u (eqToHom h)) = 1 := by
  subst h; rw [eqToHom_refl, act₂_id, cell_id]

theorem cell_act₂_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    cell (D.act₂ u (f ◁ η)) = left (D.act u f) (cell (D.act₂ u η)) := by
  rw [left_cell]
  refine (congrArg cell ((D.fn u).map_whiskerLeft f η)).trans ?_
  rw [cell_comp, cell_comp, cell_eqToHom, cell_eqToHom, one_mul, mul_one]
  rfl

theorem cell_act₂_whiskerRight {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    cell (D.act₂ u (η ▷ g)) = right (D.act u g) (cell (D.act₂ u η)) := by
  rw [right_cell]
  refine (congrArg cell ((D.fn u).map_whiskerRight η g)).trans ?_
  rw [cell_comp, cell_comp, cell_eqToHom, cell_eqToHom, one_mul, mul_one]
  rfl

theorem cell_act₂_associator_hom {d : D.cat p} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cell (D.act₂ u (α_ f g h).hom) = 1 := by
  rw [Bicategory.Strict.associator_eqToIso, eqToIso.hom, cell_act₂_eqToHom]

theorem cell_act₂_associator_inv {d : D.cat p} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cell (D.act₂ u (α_ f g h).inv) = 1 := by
  rw [Bicategory.Strict.associator_eqToIso, eqToIso.inv, cell_act₂_eqToHom]

theorem cell_act₂_leftUnitor_hom (f : a ⟶ b) : cell (D.act₂ u (λ_ f).hom) = 1 := by
  rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, cell_act₂_eqToHom]

theorem cell_act₂_rightUnitor_hom (f : a ⟶ b) : cell (D.act₂ u (ρ_ f).hom) = 1 := by
  rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, cell_act₂_eqToHom]

theorem heq_act (f : a ⟶ b) : HEq (D.act (u ≫ v) f) (D.act v (D.act u f)) := by
  have h := D.fn_comp u v a b
  have key {x y x' y' : D.cat r} (hx : x = x') (hy : y = y') {F : (a ⟶ b) ⥤ (x ⟶ y)}
      {G : (a ⟶ b) ⥤ (x' ⟶ y')} (h : HEq F G) : HEq (F.obj f) (G.obj f) := by
    subst hx; subst hy; rw [eq_of_heq h]
  exact key (D.onObj_comp u v a) (D.onObj_comp u v b) h

theorem cell_act₂ {f g : a ⟶ b} (η : f ⟶ g) :
    cell (D.act₂ (u ≫ v) η) = cell (D.act₂ v (D.act₂ u η)) := by
  have h := D.fn_comp u v a b
  have key {x y x' y' : D.cat r} (hx : x = x') (hy : y = y') {F : (a ⟶ b) ⥤ (x ⟶ y)}
      {G : (a ⟶ b) ⥤ (x' ⟶ y')} (h : HEq F G) : cell (F.map η) = cell (G.map η) := by
    subst hx; subst hy; rw [eq_of_heq h]
  exact key (D.onObj_comp u v a) (D.onObj_comp u v b) h

theorem left_act (f : a ⟶ b) : left (D.act (u ≫ v) f) = left (D.act v (D.act u f)) :=
  left_heq (D.onObj_comp u v a) (D.onObj_comp u v b) (D.heq_act u v f)

end TwoDiagram

end FurtherProofs.CoherentSections
