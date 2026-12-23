import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.PushFun

/-!
# Restriction of diagrams of 2-categories

## Main definitions

* `TwoDiagram.restrict D r`: the restriction of a diagram along a functor;
* `TwoDiagram.pull D r`: the identity transformation to the restriction;
* `TwoDiagram.along D α`: the transformation of restrictions of a natural transformation.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram

variable {k : Type w} [Field k] {P Q : Type u} [SmallCategory P] [SmallCategory Q]

namespace TwoDiagram

variable (D : TwoDiagram.{w, u} k P)

theorem heq_act₂_comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) {a b : D.cat p} {f g : a ⟶ b}
    (η : f ⟶ g) : GrayCategories.cell (D.act₂ (u ≫ v) η) =
      GrayCategories.cell (D.act₂ v (D.act₂ u η)) := by
  have h := D.fn_comp u v a b
  have key {x y x' y' : D.cat r} (hx : x = x') (hy : y = y') {F : (a ⟶ b) ⥤ (x ⟶ y)}
      {G : (a ⟶ b) ⥤ (x' ⟶ y')} (h : HEq F G) :
      GrayCategories.cell (F.map η) = GrayCategories.cell (G.map η) := by
    subst hx; subst hy; rw [eq_of_heq h]
  exact key (D.onObj_comp u v a) (D.onObj_comp u v b) h

theorem heq_act₂_congr {p q : P} {u v : p ⟶ q} (h : u = v) {a b : D.cat p} {f g : a ⟶ b}
    (η : f ⟶ g) : GrayCategories.cell (D.act₂ u η) = GrayCategories.cell (D.act₂ v η) := by
  subst h; rfl

/-- The restriction of a diagram along a functor. -/
@[reducible]
def restrict (r : Q ⥤ P) : TwoDiagram.{w, u} k Q where
  cat q := D.cat (r.obj q)
  onObj u := D.onObj (r.map u)
  fn u := D.fn (r.map u)
  faithful u a b := D.faithful (r.map u) a b
  onObj_id q a := by rw [r.map_id, D.onObj_id]
  onObj_comp u v a := by rw [r.map_comp, D.onObj_comp]
  fn_id q a b := by rw [r.map_id]; exact D.fn_id _ a b
  fn_comp u v a b := by rw [r.map_comp]; exact D.fn_comp _ _ a b

/-- The identity transformation to the restriction of a diagram. -/
@[reducible]
def pull (r : Q ⥤ P) : Mor r D (D.restrict r) where
  onObj _ a := a
  fn q := LinearTwoFun.id (D.cat (r.obj q))
  natural _ _ _ _ _ _ := rfl

/-- The transformation of restrictions of a natural transformation. -/
@[reducible]
def along {r s : Q ⥤ P} (α : r ⟶ s) : Mor (𝟭 Q) (D.restrict r) (D.restrict s) where
  onObj q := D.onObj (α.app q)
  fn q := D.fn (α.app q)
  natural {q q'} u _ _ _ _ η := (D.heq_act₂_comp (r.map u) (α.app q') η).symm.trans
    ((D.heq_act₂_congr (α.naturality u) η).trans (D.heq_act₂_comp (α.app q) (s.map u) η))

end TwoDiagram

end FurtherProofs.CoherentSections
