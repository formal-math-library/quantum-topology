/-
Strict 2-functors which are equivariant for actions of braided categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.PureTensors

/-!
# Equivariant 2-functors

A strict 2-functor between the 2-categories of two linear Gray categories over `E` and `E'` is
*equivariant* over a functor from `E` to `E'` if it takes the action of `E` to the action of `E'`.
Tensoring with an object is equivariant, and so are the functors over a braided functor.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open scoped MonoidalCategory

variable {k : Type w} [Field k] {ι ι' : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type v'} [Category.{u} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E']

/-- A strict 2-functor between 2-categories of two linear Gray categories over `E` and `E'` that is
equivariant for the actions of `E` and `E'` over a functor `E ⥤ E'`. -/
structure EquivariantFun (t : E ⥤ E') [t.LaxMonoidal] (X : CentralCat.{w, u} k ι E)
    (Y : CentralCat.{w, u} k ι' E') (i j : ι) (i' j' : ι') where
  /-- The map of objects. -/
  obj : X.toGrayCat.hom i j → Y.toGrayCat.hom i' j'
  /-- The strict 2-functor. -/
  fn : LinearTwoFun (X.toGrayCat.hom i j) (Y.toGrayCat.hom i' j') obj
  /-- The value of the action is the action on the value. -/
  iso (x : X.toGrayCat.hom i j) (e : E) : (fn.map x x).obj (act X x e) ≅ act Y (obj x) (t.obj e)
  /-- The isomorphisms are natural. -/
  natural (x : X.toGrayCat.hom i j) {e e' : E} (s : e ⟶ e') :
    mapFun fn (actMap X x s) * cell (iso x e').hom =
      cell (iso x e).hom * actMap Y (obj x) (t.map s)
  /-- They respect the unit of `E`. -/
  unit (x : X.toGrayCat.hom i j) : mapFun fn (cell (actUnit X x).hom) * cell (iso x (𝟙_ E)).hom =
    cell (actUnit Y (obj x)).hom * actMap Y (obj x) (Functor.LaxMonoidal.ε t)
  /-- They respect tensor products in `E`. -/
  tensor (x : X.toGrayCat.hom i j) (e e' : E) :
    mapFun fn (cell (actTensor X x e e').hom) * cell (iso x (e ⊗ e')).hom =
      right ((fn.map x x).obj (act X x e')) (cell (iso x e).hom) *
        left (act Y (obj x) (t.obj e)) (cell (iso x e').hom) *
        cell (actTensor Y (obj x) (t.obj e) (t.obj e')).hom *
        actMap Y (obj x) (Functor.LaxMonoidal.μ t e e')
  /-- They are compatible with the passages past 1-morphisms. -/
  passage {x y : X.toGrayCat.hom i j} (e : E) (p : x ⟶ y) :
    mapFun fn (cell (pass X e p).hom) * left ((fn.map x y).obj p) (cell (iso y e).hom) =
      right ((fn.map x y).obj p) (cell (iso x e).hom) *
        cell (pass Y (t.obj e) ((fn.map x y).obj p)).hom

/-- In a square of elements of which two are invertible the inverses may be moved. -/
theorem mul_eq_of_inverse {M : Type*} [Monoid M] {a b c d a' d' : M} (h : a * b = c * d)
    (ha : a' * a = 1) (hd : d * d' = 1) : b * d' = a' * c := by
  rw [← one_mul b, ← ha, mul_assoc a', h, mul_assoc, mul_assoc, hd, mul_one]

/-- In a square of elements of which three are invertible the inverses may be moved. -/
theorem mul_mul_eq_of_inverse {M : Type*} [Monoid M] {a b c d a' b' c' : M} (h : a * b = c * d)
    (ha : a * a' = 1) (hb : b * b' = 1) (hc : c' * c = 1) : d * b' * a' = c' := by
  rw [← one_mul d, ← hc, mul_assoc c', ← h, mul_assoc c', mul_assoc c', mul_assoc a, hb, mul_one,
    ha, mul_one]

namespace EquivariantFun

variable {t : E ⥤ E'} [t.LaxMonoidal] {X D : CentralCat.{w, u} k ι E}
  {Y D' : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'} (F : EquivariantFun t X Y i j i' j')

theorem inv_natural (x : X.toGrayCat.hom i j) {e e' : E} (s : e ⟶ e') :
    cell (F.iso x e).inv * mapFun F.fn (actMap X x s) =
      actMap Y (F.obj x) (t.map s) * cell (F.iso x e').inv :=
  (mul_eq_of_inverse (F.natural x s).symm (cell_inv_hom _) (cell_hom_inv _)).symm

theorem inv_unit (x : X.toGrayCat.hom i j) :
    actMap Y (F.obj x) (Functor.LaxMonoidal.ε t) * cell (F.iso x (𝟙_ E)).inv *
        mapFun F.fn (cell (actUnit X x).inv) = cell (actUnit Y (F.obj x)).inv :=
  mul_mul_eq_of_inverse (F.unit x) (by rw [← map_mul, cell_hom_inv, map_one]) (cell_hom_inv _)
    (cell_inv_hom _)

theorem inv_tensor (x : X.toGrayCat.hom i j) (e e' : E) :
    actMap Y (F.obj x) (Functor.LaxMonoidal.μ t e e') * cell (F.iso x (e ⊗ e')).inv *
        mapFun F.fn (cell (actTensor X x e e').inv) =
      cell (actTensor Y (F.obj x) (t.obj e) (t.obj e')).inv *
        left (act Y (F.obj x) (t.obj e)) (cell (F.iso x e').inv) *
        right ((F.fn.map x x).obj (act X x e')) (cell (F.iso x e).inv) :=
  mul_mul_eq_of_inverse (F.tensor x e e') (by rw [← map_mul, cell_hom_inv, map_one])
    (cell_hom_inv _) (by
      simp only [mul_assoc]
      rw [← mul_assoc (right _ (cell (F.iso x e).inv)), ← map_mul, cell_inv_hom, map_one, one_mul,
        ← mul_assoc (left _ (cell (F.iso x e').inv)), ← map_mul, cell_inv_hom, map_one, one_mul,
        cell_inv_hom])

theorem inv_pass {x y : X.toGrayCat.hom i j} (e : E) (p : x ⟶ y) :
    right ((F.fn.map x y).obj p) (cell (F.iso x e).inv) * mapFun F.fn (cell (pass X e p).hom) =
      cell (RelativeProduct.pass Y (t.obj e) ((F.fn.map x y).obj p)).hom *
        left ((F.fn.map x y).obj p) (cell (F.iso y e).inv) :=
  (mul_eq_of_inverse (F.passage e p).symm (by rw [← map_mul, cell_inv_hom, map_one])
    (by rw [← map_mul, cell_hom_inv, map_one])).symm

end EquivariantFun

end FurtherProofs.RelativeProduct
