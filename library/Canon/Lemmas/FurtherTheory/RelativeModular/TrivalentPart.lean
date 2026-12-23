/-
Parts of drawings whose vertices have three ends.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphPicture

/-!
# Trivalent drawings

A drawing of a coloured graph is trivalent when all its vertices have three ends.

## Main definitions

* `FurtherTheory.IsTrivalent`: the vertices of a part of a drawing have three ends.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe v u

namespace FurtherTheory

open PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {a b c : Drawings (graphCoupons C)}

/-- A part of a drawing whose vertices have three ends. -/
def IsTrivalent (d : a ⟶ b) : Prop :=
  ∀ s ∈ drawnStars (graphCoupons C) d, s.2.2.length = 3

/-- A part with one layer more. -/
theorem isTrivalent_cons {d : a ⟶ b}
    {l : @Quiver.Hom (Rows (pieceDom (graphCoupons C)) (pieceCod (graphCoupons C))) _ b c} :
    IsTrivalent (show a ⟶ c from Quiver.Path.cons d l) ↔
      IsTrivalent d ∧ ∀ v, l.1.2.1 = .inl v → v.1.length = 3 := by
  obtain ⟨⟨p, v | x, q⟩, ha, hb⟩ := l
  · exact List.forall_mem_append.trans (and_congr Iff.rfl (by simp))
  · simp [IsTrivalent, drawnStars]

/-- A part without layers. -/
theorem IsTrivalent.id (a : Drawings (graphCoupons C)) : IsTrivalent (𝟙 a) :=
  List.forall_mem_nil _

/-- A part above another. -/
theorem isTrivalent_comp {d : a ⟶ b} : ∀ {c : Drawings (graphCoupons C)} {e : b ⟶ c},
    IsTrivalent (d ≫ e) ↔ IsTrivalent d ∧ IsTrivalent e
  | _, .nil => (and_iff_left (IsTrivalent.id b)).symm
  | _, .cons e _ => (isTrivalent_cons (d := d ≫ e)).trans ((and_congr_left' isTrivalent_comp).trans
      (and_assoc.trans (and_congr_right' isTrivalent_cons.symm)))

/-- A part with strands on its left. -/
theorem isTrivalent_leftStrands (p : List (C × Bool)) :
    ∀ {b : Drawings (graphCoupons C)} {d : a ⟶ b},
      IsTrivalent ((leftStrands p).map d) ↔ IsTrivalent d
  | _, .nil => Iff.rfl
  | _, .cons _ l => (isTrivalent_cons (l := leftStrandsHom p l)).trans
      ((and_congr_left' (isTrivalent_leftStrands p)).trans isTrivalent_cons.symm)

/-- A part with strands on its right. -/
theorem isTrivalent_rightStrands (q : List (C × Bool)) :
    ∀ {b : Drawings (graphCoupons C)} {d : a ⟶ b},
      IsTrivalent ((rightStrands q).map d) ↔ IsTrivalent d
  | _, .nil => Iff.rfl
  | _, .cons _ l => (isTrivalent_cons (l := rightStrandsHom q l)).trans
      ((and_congr_left' (isTrivalent_rightStrands q)).trans isTrivalent_cons.symm)

/-- One trivalent part above another. -/
theorem IsTrivalent.comp {f : a ⟶ b} {g : b ⟶ c} (hf : IsTrivalent f) (hg : IsTrivalent g) :
    IsTrivalent (f ≫ g) :=
  isTrivalent_comp.2 ⟨hf, hg⟩

/-- A trivalent part with strands on its left. -/
theorem IsTrivalent.left (p : List (C × Bool)) {f : a ⟶ b} (hf : IsTrivalent f) :
    IsTrivalent ((leftStrands p).map f) :=
  (isTrivalent_leftStrands p).2 hf

/-- A trivalent part with strands on its right. -/
theorem IsTrivalent.right (q : List (C × Bool)) {f : a ⟶ b} (hf : IsTrivalent f) :
    IsTrivalent ((rightStrands q).map f) :=
  (isTrivalent_rightStrands q).2 hf

/-- A vertex with three ends. -/
theorem IsTrivalent.vertex (x y z : C × Bool) (φ : 𝟙_ C ⟶ rowObj (endRow _root_.id [x, y, z])) :
    IsTrivalent (vertexLayer (graphCoupons C) [x, y, z] φ) :=
  List.forall_mem_singleton.2 rfl

/-- A lowest point. -/
theorem IsTrivalent.lowest (x : C) (s : Bool) : IsTrivalent (cupRight (graphCoupons C) x s) :=
  List.forall_mem_nil _

/-- A highest point. -/
theorem IsTrivalent.highest (x : C) (s : Bool) : IsTrivalent (capRight (graphCoupons C) x s) :=
  List.forall_mem_nil _

end FurtherTheory
