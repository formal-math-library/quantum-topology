import Canon.Other.Proofs.Lemmas.Category.TriangleCalculus
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.HomCongr

/-!
# Adjunctions in a calculus of triangles and in a bicategory

A calculus of triangles is compared with a bicategory by functors on the categories of arrows,
bijective on morphisms, and an isomorphism of the composite with the third edge for every triangle.
The units and counits that satisfy the triangle identities in the calculus are then those of the
adjunctions in the bicategory.

## Main definitions and results

* `Published3.Links.TriangleComparison`: comparisons of a calculus of triangles with a bicategory.
* `Published3.Links.TriangleComparison.nonempty_adjunction_iff`: the adjunctions.
-/

open CategoryTheory Bicategory
open Canon (TriangleCalculus)
open Canon.TriangleCalculus (IsZigzag)

namespace Published3.Links

/-- A comparison of a calculus of triangles with a bicategory. -/
structure TriangleComparison (A : TriangleCalculus) (B : Type) [Bicategory.{0, 0} B] where
  /-- The objects. -/
  obj : A.Obj → B
  /-- The arrows. -/
  arr {x y : A.Obj} : A.Arr x y → (obj x ⟶ obj y)
  /-- The morphisms of arrows. -/
  hom {x y : A.Obj} {p q : A.Arr x y} : (p ⟶ q) ≃ (arr p ⟶ arr q)
  hom_id {x y : A.Obj} (p : A.Arr x y) : hom (𝟙 p) = 𝟙 (arr p)
  hom_comp {x y : A.Obj} {p q r : A.Arr x y} (φ : p ⟶ q) (ψ : q ⟶ r) :
    hom (φ ≫ ψ) = hom φ ≫ hom ψ
  /-- The two short edges of a triangle compose to the long one. -/
  tri {x y z : A.Obj} {p : A.Arr x y} {q : A.Arr y z} {r : A.Arr x z} (t : A.Tri p q r) :
    arr p ≫ arr q ≅ arr r
  tri_hcomp {x y z : A.Obj} {p p' : A.Arr x y} {q q' : A.Arr y z} {r r' : A.Arr x z}
    (t : A.Tri p q r) (t' : A.Tri p' q' r') (φ : p ⟶ p') (ψ : q ⟶ q') :
    (tri t).hom ≫ hom (A.hcomp t t' φ ψ) = hom φ ▷ arr q ≫ arr p' ◁ hom ψ ≫ (tri t').hom
  /-- The identity arrows. -/
  unit (x : A.Obj) : 𝟙 (obj x) ≅ arr (A.unit x)
  tri_left {x y : A.Obj} (q : A.Arr x y) :
    (unit x).hom ▷ arr q ≫ (tri (A.left q)).hom = (λ_ (arr q)).hom
  tri_right {x y : A.Obj} (p : A.Arr x y) :
    arr p ◁ (unit y).hom ≫ (tri (A.right p)).hom = (ρ_ (arr p)).hom
  tri_tetra {x y z w : A.Obj} {p : A.Arr x y} {q : A.Arr y z} {s : A.Arr z w} {pq : A.Arr x z}
    {qs : A.Arr y w} {r : A.Arr x w} {t₀ : A.Tri q s qs} {t₁ : A.Tri pq s r} {t₂ : A.Tri p qs r}
    {t₃ : A.Tri p q pq} : A.IsTetra t₀ t₁ t₂ t₃ →
      (tri t₃).hom ▷ arr s ≫ (tri t₁).hom =
        (α_ _ _ _).hom ≫ arr p ◁ (tri t₀).hom ≫ (tri t₂).hom

namespace TriangleComparison

variable {A : TriangleCalculus} {B : Type} [Bicategory.{0, 0} B] (F : TriangleComparison A B)
  {x y : A.Obj} {f : A.Arr x y} {g : A.Arr y x} {b : A.Arr x x} {a : A.Arr y y} {β : A.Tri f g b}
  {α : A.Tri g f a}

/-- The unit given by a morphism to the composite of two arrows. -/
def unitHom (β : A.Tri f g b) : (A.unit x ⟶ b) ≃ (𝟙 (F.obj x) ⟶ F.arr f ≫ F.arr g) :=
  F.hom.trans (Iso.homCongr (F.unit x).symm (F.tri β).symm)

/-- The counit given by a morphism from the composite of two arrows. -/
def counitHom (α : A.Tri g f a) : (a ⟶ A.unit y) ≃ (F.arr g ≫ F.arr f ⟶ 𝟙 (F.obj y)) :=
  F.hom.trans (Iso.homCongr (F.tri α).symm (F.unit y).symm)

/-- The morphism of a horizontal composite. -/
theorem hom_hcomp {x y z : A.Obj} {p p' : A.Arr x y} {q q' : A.Arr y z} {r r' : A.Arr x z}
    (t : A.Tri p q r) (t' : A.Tri p' q' r') (φ : p ⟶ p') (ψ : q ⟶ q') :
    F.hom (A.hcomp t t' φ ψ) =
      (F.tri t).inv ≫ F.hom φ ▷ F.arr q ≫ F.arr p' ◁ F.hom ψ ≫ (F.tri t').hom :=
  (Iso.eq_inv_comp _).2 (F.tri_hcomp t t' φ ψ)

/-- The comparison at a degenerate triangle on the left. -/
theorem tri_left_inv (q : A.Arr x y) :
    (F.tri (A.left q)).inv = (λ_ (F.arr q)).inv ≫ (F.unit x).hom ▷ F.arr q :=
  ((Iso.comp_hom_eq_id _).1 (by rw [Category.assoc, F.tri_left, Iso.inv_hom_id])).symm

/-- The comparison at a degenerate triangle on the right. -/
theorem tri_right_inv (p : A.Arr x y) :
    (F.tri (A.right p)).inv = (ρ_ (F.arr p)).inv ≫ F.arr p ◁ (F.unit y).hom :=
  ((Iso.comp_hom_eq_id _).1 (by rw [Category.assoc, F.tri_right, Iso.inv_hom_id])).symm

/-- The triangle identity at the first arrow. -/
theorem isZigzag_iff (u : A.unit x ⟶ b) (v : a ⟶ A.unit y) :
    IsZigzag f g β α u v ↔ leftZigzag (F.unitHom β u) (F.counitHom α v) =
      (λ_ (F.arr f)).hom ≫ (ρ_ (F.arr f)).inv := by
  have key {e : A.Arr x y} {t₁ : A.Tri b f e} {t₂ : A.Tri f a e} (h : A.IsTetra α t₁ t₂ β) :
      F.hom (A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₂ (A.right f) (𝟙 f) v) =
        (λ_ (F.arr f)).inv ≫ leftZigzag (F.unitHom β u) (F.counitHom α v) ≫
          (ρ_ (F.arr f)).hom := by
    have h₁ : (F.tri t₁).hom ≫ (F.tri t₂).inv =
        (F.tri β).inv ▷ F.arr f ≫ (α_ _ _ _).hom ≫ F.arr f ◁ (F.tri α).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← F.tri_tetra h,
        inv_hom_whiskerRight_assoc]
    have h₂ : (F.tri (A.right f)).hom = F.arr f ◁ (F.unit y).inv ≫ (ρ_ (F.arr f)).hom := by
      rw [← F.tri_right, whiskerLeft_inv_hom_assoc]
    simp only [F.hom_comp, F.hom_hcomp, F.hom_id, F.tri_left_inv, h₂, Category.assoc,
      whiskerLeft_id, id_whiskerRight, Category.id_comp, reassoc_of% h₁]
    simp [unitHom, counitHom, bicategoricalComp]
  have hiff {e : A.Arr x y} {t₁ : A.Tri b f e} {t₂ : A.Tri f a e} (h : A.IsTetra α t₁ t₂ β) :
      A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₂ (A.right f) (𝟙 f) v = 𝟙 f ↔
        leftZigzag (F.unitHom β u) (F.counitHom α v) =
          (λ_ (F.arr f)).hom ≫ (ρ_ (F.arr f)).inv := by
    rw [← F.hom.apply_eq_iff_eq, key h, F.hom_id, Iso.inv_comp_eq, Category.comp_id,
      ← Iso.eq_comp_inv]
  obtain ⟨e, t₁, t₂, h⟩ := A.exists_isTetra α β
  exact ⟨fun ⟨_, _, _, h, h'⟩ => (hiff h).1 h', fun h' => ⟨e, t₁, t₂, h, (hiff h).2 h'⟩⟩

/-- The triangle identity at the second arrow. -/
theorem isZigzag_op_iff (u : A.unit x ⟶ b) (v : a ⟶ A.unit y) :
    IsZigzag (A := A.op) g f β α u v ↔ rightZigzag (F.unitHom β u) (F.counitHom α v) =
      (ρ_ (F.arr g)).hom ≫ (λ_ (F.arr g)).inv := by
  have key {e : A.Arr y x} {t₁ : A.Tri g b e} {t₂ : A.Tri a g e} (h : A.IsTetra β t₂ t₁ α) :
      F.hom (A.hcomp (A.right g) t₁ (𝟙 g) u ≫ A.hcomp t₂ (A.left g) v (𝟙 g)) =
        (ρ_ (F.arr g)).inv ≫ rightZigzag (F.unitHom β u) (F.counitHom α v) ≫
          (λ_ (F.arr g)).hom := by
    have h₁ : (F.tri t₁).hom ≫ (F.tri t₂).inv =
        F.arr g ◁ (F.tri β).inv ≫ (α_ _ _ _).inv ≫ (F.tri α).hom ▷ F.arr g := by
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, F.tri_tetra h, Iso.inv_hom_id_assoc,
        whiskerLeft_inv_hom_assoc]
    have h₂ : (F.tri (A.left g)).hom = (F.unit y).inv ▷ F.arr g ≫ (λ_ (F.arr g)).hom := by
      rw [← F.tri_left, inv_hom_whiskerRight_assoc]
    simp only [F.hom_comp, F.hom_hcomp, F.hom_id, F.tri_right_inv, h₂, Category.assoc,
      whiskerLeft_id, id_whiskerRight, Category.id_comp, reassoc_of% h₁]
    simp [unitHom, counitHom, bicategoricalComp]
  have hiff {e : A.Arr y x} {t₁ : A.Tri g b e} {t₂ : A.Tri a g e} (h : A.IsTetra β t₂ t₁ α) :
      A.hcomp (A.right g) t₁ (𝟙 g) u ≫ A.hcomp t₂ (A.left g) v (𝟙 g) = 𝟙 g ↔
        rightZigzag (F.unitHom β u) (F.counitHom α v) =
          (ρ_ (F.arr g)).hom ≫ (λ_ (F.arr g)).inv := by
    rw [← F.hom.apply_eq_iff_eq, key h, F.hom_id, Iso.inv_comp_eq, Category.comp_id,
      ← Iso.eq_comp_inv]
  obtain ⟨e, t₂, t₁, h⟩ := A.exists_isTetra β α
  exact ⟨fun ⟨_, _, _, h, h'⟩ => (hiff h).1 h', fun h' => ⟨e, t₁, t₂, h, (hiff h).2 h'⟩⟩

/-- **Adjunctions.** Two arrows have an adjunction in the bicategory exactly when some unit and some
counit satisfy the triangle identities in the calculus, for any given composites. -/
theorem nonempty_adjunction_iff (β : A.Tri f g b) (α : A.Tri g f a) :
    Nonempty (F.arr f ⊣ F.arr g) ↔ ∃ (u : A.unit x ⟶ b) (v : a ⟶ A.unit y),
      IsZigzag f g β α u v ∧ IsZigzag (A := A.op) g f β α u v := by
  simp only [F.isZigzag_iff, F.isZigzag_op_iff]
  exact ⟨fun ⟨h⟩ => ⟨(F.unitHom β).symm h.unit, (F.counitHom α).symm h.counit, by simp, by simp⟩,
    fun ⟨u, v, h, h'⟩ => ⟨⟨F.unitHom β u, F.counitHom α v, h, h'⟩⟩⟩

end TriangleComparison

end Published3.Links
