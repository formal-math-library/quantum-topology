/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Action

/-!
# The groupoid of isomorphisms over the elements of an acting group

Let a group `G` act on a monoidal category by functors `F a`.  The isomorphisms `X ≅ F a Y`, for all
`a`, are the morphisms of a groupoid, in which equations between them are solved.

## Main definitions

* `TensorCat.GroupAction.Total`: the groupoid.
* `TensorCat.GroupAction.arrow`: an isomorphism `X ≅ F a Y` as a morphism of the groupoid.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The objects of the category on which a group acts, with isomorphisms over the elements of this
group. -/
structure Total (_ : GroupAction G C) where
  /-- The object. -/
  obj : C

variable (T : GroupAction G C) {X Y Z : C} {a b c : G}

/-- An isomorphism over an element of the group. -/
structure Total.Hom (X Y : T.Total) where
  /-- The element. -/
  elem : G
  /-- The isomorphism. -/
  iso : X.obj ≅ (T.F elem).obj Y.obj

theorem Total.mk_compIso (h : a * b = c) (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F b).obj Z) :
    (⟨a * b, T.compIso rfl f g⟩ : Total.Hom T ⟨X⟩ ⟨Z⟩) = ⟨c, T.compIso h f g⟩ := by
  subst h
  rfl

instance : Category T.Total where
  Hom := Total.Hom T
  id X := ⟨1, (T.unitIso.app X.obj).symm⟩
  comp f g := ⟨f.elem * g.elem, T.compIso rfl f.iso g.iso⟩
  id_comp f := by
    rw [Total.mk_compIso T (one_mul _), T.unitIso_compIso]
  comp_id f := by
    rw [Total.mk_compIso T (mul_one _), T.compIso_unitIso]
  assoc f g h := by
    rw [Total.mk_compIso T (mul_assoc _ _ _), T.compIso_assoc _ _ _ rfl _ rfl rfl]

theorem Total.exists_inv {X Y : T.Total} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  refine ⟨⟨f.elem⁻¹, T.leftDivIso (mul_inv_cancel _) f.iso (T.unitIso.app _).symm⟩, ?_⟩
  exact (Total.mk_compIso T (mul_inv_cancel _) _ _).trans (by rw [T.compIso_leftDivIso]; rfl)

instance {X Y : T.Total} (f : X ⟶ Y) : IsIso f := by
  obtain ⟨g, hg⟩ := Total.exists_inv T f
  obtain ⟨h, hh⟩ := Total.exists_inv T g
  refine ⟨g, hg, ?_⟩
  have : h = f := by rw [← Category.id_comp h, ← hg, Category.assoc, hh, Category.comp_id]
  rwa [this] at hh

/-- An isomorphism over an element of the group. -/
def arrow (f : X ≅ (T.F a).obj Y) : (⟨X⟩ : T.Total) ⟶ ⟨Y⟩ :=
  ⟨a, f⟩

theorem arrow_comp (h : a * b = c) (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F b).obj Z) :
    T.arrow f ≫ T.arrow g = T.arrow (T.compIso h f g) :=
  Total.mk_compIso T h f g

theorem arrow_inj {f f' : X ≅ (T.F a).obj Y} (h : T.arrow f = T.arrow f') : f = f' := by
  injection h

/-- A morphism of the groupoid is an isomorphism over its element. -/
theorem exists_arrow_eq (m : (⟨X⟩ : T.Total) ⟶ ⟨Y⟩) (h : m.elem = a) :
    ∃ f : X ≅ (T.F a).obj Y, T.arrow f = m := by
  subst h
  exact ⟨m.iso, rfl⟩

end TensorCat.GroupAction

end
