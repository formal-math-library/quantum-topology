/-
Linear 2-categories with an action and the strict 2-functors that commute with it.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Functors

/-!
# Linear 2-categories with an action

The objects of a linear Gray monoid act on the right modules over it by strict 2-functors, and its
1-morphisms by transformations of these.

## Main definitions

* `ActedFamily k ι S`: linear 2-categories with an action of a quiver `S`.
* `ActedFamily.Fun M i j`: strict 2-functors that commute with the action.
* `ActedFamily.Trans U V`: their transformations that commute with the action.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells

/-- Linear 2-categories on which the vertices of a quiver act by strict 2-functors and its edges by
transformations. -/
structure ActedFamily (k : Type w) [Field k] (ι : Type) (S : Type u) [Quiver.{u} S] where
  /-- The 2-categories. -/
  hom (i : ι) : LinearTwoCat.{w, u} k
  /-- The action of vertices on objects. -/
  act {i : ι} (r : S) (x : hom i) : hom i
  /-- The action of vertices. -/
  fn {i : ι} (r : S) : LinearTwoFun (hom i) (hom i) (act r)
  /-- The action of edges on objects. -/
  edge {i : ι} {r s : S} (φ : r ⟶ s) (x : hom i) : act r x ⟶ act s x
  /-- The action of edges is natural. -/
  swap {i : ι} {r s : S} (φ : r ⟶ s) {x y : hom i} (p : x ⟶ y) :
    ((fn r).map x y).obj p ≫ edge φ y ≅ edge φ x ≫ ((fn s).map x y).obj p
  /-- The naturality at an identity. -/
  swap_id {i : ι} {r s : S} (φ : r ⟶ s) (x : hom i) : cell (swap φ (𝟙 x)).hom = 1
  /-- The naturality at a composite. -/
  swap_comp {i : ι} {r s : S} (φ : r ⟶ s) {x y z : hom i} (p : x ⟶ y) (q : y ⟶ z) :
    cell (swap φ (p ≫ q)).hom = left (((fn r).map x y).obj p) (cell (swap φ q).hom) *
      right (((fn s).map y z).obj q) (cell (swap φ p).hom)

namespace ActedFamily

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  (M : ActedFamily.{w, u} k ι S)

/-- A strict 2-functor that commutes with the action. -/
structure Fun (i j : ι) where
  /-- The map of objects. -/
  obj : M.hom j → M.hom i
  /-- The 2-functor. -/
  fn : LinearTwoFun (M.hom j) (M.hom i) obj
  /-- It commutes with vertices on objects. -/
  obj_act (r : S) (x : M.hom j) : obj (M.act r x) = M.act r (obj x)
  /-- It commutes with vertices. -/
  fn_act (r : S) (x y : M.hom j) :
    (M.fn r).map x y ⋙ fn.map _ _ ≍ fn.map x y ⋙ (M.fn r).map _ _
  /-- It commutes with edges. -/
  fn_edge {r s : S} (φ : r ⟶ s) (x : M.hom j) :
    (fn.map _ _).obj (M.edge φ x) ≍ M.edge φ (obj x)
  /-- It preserves the naturality of edges. -/
  fn_swap {r s : S} (φ : r ⟶ s) {x y : M.hom j} (p : x ⟶ y) :
    cell ((fn.map _ _).map (M.swap φ p).hom) = cell (M.swap φ ((fn.map x y).obj p)).hom

variable {M} {i j : ι}

/-- A transformation of strict 2-functors that commutes with the action. -/
structure Trans (U V : M.Fun i j) where
  /-- The components. -/
  app (x : M.hom j) : U.obj x ⟶ V.obj x
  /-- They are natural. -/
  nat {x y : M.hom j} (p : x ⟶ y) :
    app x ≫ (V.fn.map x y).obj p ≅ (U.fn.map x y).obj p ≫ app y
  /-- The naturality respects 2-morphisms. -/
  natural {x y : M.hom j} {p q : x ⟶ y} (θ : p ⟶ q) :
    app x ◁ (V.fn.map x y).map θ ≫ (nat q).hom = (nat p).hom ≫ (U.fn.map x y).map θ ▷ app y
  /-- The naturality at an identity. -/
  nat_id (x : M.hom j) : cell (nat (𝟙 x)).hom = 1
  /-- The naturality at a composite. -/
  nat_comp {x y z : M.hom j} (p : x ⟶ y) (q : y ⟶ z) : cell (nat (p ≫ q)).hom =
    right ((V.fn.map y z).obj q) (cell (nat p).hom) * left ((U.fn.map x y).obj p) (cell (nat q).hom)
  /-- The components commute with vertices. -/
  app_act (r : S) (x : M.hom j) : app (M.act r x) ≍ ((M.fn r).map _ _).obj (app x)
  /-- The naturality commutes with vertices. -/
  nat_act (r : S) {x y : M.hom j} (p : x ⟶ y) :
    cell (nat (((M.fn r).map x y).obj p)).hom = mapFun (M.fn r) (cell (nat p).hom)
  /-- The naturality at edges. -/
  nat_edge {r s : S} (φ : r ⟶ s) (x : M.hom j) :
    cell (nat (M.edge φ x)).hom = cell (M.swap φ (app x)).hom

end ActedFamily

end FurtherProofs.MultifusionClassification
