/-
The multiplication on the object through which a commutative monad on the unit splits.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.SplitAlgebras

/-!
# The product of a split algebra

The object through which a commutative monad on the unit of a linear Gray monoid splits is an
algebra: a product descends along the free 1-morphism.

## Main definitions

* `SplitAlgebra.Product S`: products on the object of which the free 1-morphism is a unit.
* `SplitAlgebra.Product.multiplication`, `SplitAlgebra.Product.scalars`: their products with the
  objects.

## Main results

* `SplitAlgebra.nonempty_product`: there is a product.
-/

universe w u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)
open Algebroid.ModuleHom (left_of_arr right_of_arr cell_of_cell)

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

namespace SplitAlgebra

variable (S : SplitAlgebra D)

/-- A product on the object through which the monad splits: the monad acts on it by scalars, and the
free 1-morphism is a left unit for the product, linearly. -/
structure Product where
  /-- The scalars. -/
  scalar : S.monAt S.obj ⟶ 𝟙 S.obj
  /-- They are the action. -/
  left_scalar : left S.free (Cells.cell scalar) =
    Cells.crossInv D S.mon S.free * Cells.cell S.split.act
  /-- The product. -/
  prod : D.tensor S.obj S.obj ⟶ S.obj
  /-- The left unit. -/
  unit : S.freeAt S.obj ≫ prod ≅ 𝟙 S.obj
  /-- It is linear. -/
  act_unit : right prod (tensorRight D S.obj (Cells.cell S.split.act)) * Cells.cell unit.hom =
    left (S.monAt S.obj) (Cells.cell unit.hom) * Cells.cell scalar

/-- **There is a product** if idempotents split. -/
theorem nonempty_product [IsIdempotentComplete (D.tensor S.obj S.obj ⟶ S.obj)] :
    Nonempty S.Product := by
  obtain ⟨a, ha⟩ := S.exists_scalar
  obtain ⟨μ, η, S', h₁, h₂, h₃⟩ := S.exists_splitAt S.obj
  have hη : Cells.cell η * Cells.cell a = 1 := by
    refine (Cells.cell_comp η a).symm.trans ((congrArg Cells.cell (S.split.whiskerLeft_injective
      (x := η ≫ a) (y := 𝟙 _) (Cells.cell_injective ?_))).trans (Cells.cell_id _))
    have e₁ := Cells.crossInv_natural_left D S.one S.free
    have e₂ := congrArg Cells.cell S.split.act_one
    simp only [Cells.cell_comp, ← Cells.right_cell, Cells.cell_leftUnitor_hom] at e₂
    rw [left_left_unit, right_left_unit, Cells.crossInv_id_left, Cells.tensorRight_unit,
      one_mul] at e₁
    rw [← Cells.left_cell, ← Cells.left_cell, Cells.cell_comp, map_mul, ha, h₂, ← mul_assoc, e₁, e₂,
      Cells.cell_id, map_one]
  have hμ : Cells.cell μ * Cells.cell a =
      left (S.monAt S.obj) (Cells.cell a) * Cells.cell a := by
    have e₁ := Cells.crossInv_natural_left D S.mul S.free
    have e₂ := Cells.exchange S.freeSwap.hom a
    simp only [Cells.crossInv_comp_left, left_left_unit, right_left_unit, left_right_unit,
      Cells.tensorRight_unit] at e₁
    rw [Cells.right_id_cell, cell_freeSwap, Cells.left_comp_apply, Cells.left_comp_apply, ha,
      map_mul, right_monAt] at e₂
    refine Cells.IsHom.eq_of_left (p := S.free) (fun _ _ => S.split.whiskerLeft_injective)
      ((Cells.isHom_cell μ).mul (Cells.isHom_cell a))
        ((((Cells.isHom_cell a).left _).congr rfl (Strict.comp_id _)).mul (Cells.isHom_cell a)) ?_
    rw [map_mul, map_mul, ha, h₁, ← mul_assoc, ← mul_assoc, e₁, e₂, mul_assoc, S.cell_act_mul]
    simp only [mul_assoc]
  obtain ⟨m, θ, hθ⟩ := S'.exists_descended (h := 𝟙 S.obj) ((ρ_ _).hom ≫ a)
    (Cells.cell_injective (by
      simpa only [Cells.cell_comp, ← Cells.right_cell, Cells.right_id_cell,
        Cells.cell_rightUnitor_hom, one_mul, Cells.cell_leftUnitor_hom] using hη))
    (Cells.cell_injective (by
      simpa only [Cells.cell_comp, ← Cells.right_cell, ← Cells.left_cell, Cells.right_id_cell,
        Cells.cell_rightUnitor_hom, one_mul, Cells.cell_associator_hom, map_mul, map_one]
        using hμ))
  refine ⟨⟨a, ha, m, θ, ?_⟩⟩
  have h := congrArg Cells.cell hθ
  simpa only [Cells.cell_comp, ← Cells.right_cell, ← Cells.left_cell, Cells.cell_rightUnitor_hom,
    one_mul, Cells.cell_associator_hom, h₃] using h

namespace Product

variable {S} (P : S.Product)

/-- The products with an object. -/
def mulAt (s : D.hom 0 0) : D.tensor S.obj (D.tensor S.obj s) ⟶ D.tensor S.obj s :=
  castArr (((D.right s).map _ _).obj P.prod) (D.tensor_assoc _ _ _) rfl

theorem arr_mulAt (s : D.hom 0 0) : arr (P.mulAt s) = rightArr D s (arr P.prod) := arr_castArr _ _ _

variable (S) in
/-- The products of the free 1-morphism with the objects are natural. -/
def freeAtSwap {s t : D.hom 0 0} (g : s ⟶ t) :
    S.freeAt s ≫ ((D.left S.obj).map s t).obj g ≅ g ≫ S.freeAt t :=
  castIso (D.interchange S.free g)
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_freeAt]
      rfl)
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_freeAt]
      exact congrArg (hcomp · _) (leftArr_unit D (arr g)))

theorem cell_freeAtSwap {s t : D.hom 0 0} (g : s ⟶ t) :
    Cells.cell (freeAtSwap S g).hom = Cells.cross D S.free g :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The left unit of the products with an object. -/
def unitAt (s : D.hom 0 0) :
    S.freeAt (D.tensor S.obj s) ≫ P.mulAt s ≅ 𝟙 (D.tensor S.obj s) :=
  castIso (((D.right s).map _ _).mapIso P.unit)
    (by
      refine (congrArg arr ((D.right s).map_comp _ _)).trans ?_
      rw [arr_comp_eq, arr_comp_eq, arr_mulAt, arr_freeAt]
      refine congrArg (hcomp · _) ?_
      exact (congrArg (rightArr D s) (S.arr_freeAt _)).trans (rightArr_rightArr D _ _ _))
    (congrArg arr ((D.right s).map_id _))

theorem cell_unitAt (s : D.hom 0 0) :
    Cells.cell (P.unitAt s).hom = tensorRight D s (Cells.cell P.unit.hom) :=
  cell_of_cell (cell_castIso_hom _ _ _)

variable (S) in
theorem left_freeAt (s : D.hom 0 0) :
    left (S.freeAt s) = left (((D.right s).map _ _).obj S.free) := left_of_arr (S.arr_freeAt s)

variable (S) in
theorem right_freeAt (s : D.hom 0 0) :
    right (S.freeAt s) = right (((D.right s).map _ _).obj S.free) := right_of_arr (S.arr_freeAt s)

theorem right_mulAt (s : D.hom 0 0) :
    right (P.mulAt s) = right (((D.right s).map _ _).obj P.prod) := right_of_arr (P.arr_mulAt s)

/-- **The object as a multiplication** on the linear 2-category. -/
def multiplication : Multiplication (D.left (l := 0) S.obj) where
  one := S.freeAt
  swap := freeAtSwap S
  swap_natural η := by
    have h := Cells.cross_natural_right D S.free η
    rw [Cells.tensorLeft_unit] at h
    rw [cell_freeAtSwap, cell_freeAtSwap, left_freeAt, right_freeAt]
    exact h
  swap_comp g h := by
    rw [cell_freeAtSwap, cell_freeAtSwap, cell_freeAtSwap, Cells.cross_comp_right, left_left_unit]
  faithful := S.freeAt_faithful
  mul := P.mulAt
  unit := P.unitAt

variable (S) in
/-- The products of the monad with the objects are natural. -/
def monAtSwap {s t : D.hom 0 0} (g : s ⟶ t) : S.monAt s ≫ g ≅ g ≫ S.monAt t :=
  castIso (D.interchange S.mon g)
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_monAt]
      exact congrArg (hcomp _) (leftArr_unit D (arr g)))
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_monAt]
      exact congrArg (hcomp · _) (leftArr_unit D (arr g)))

theorem cell_monAtSwap {s t : D.hom 0 0} (g : s ⟶ t) :
    Cells.cell (monAtSwap S g).hom = Cells.cross D S.mon g :=
  cell_of_cell (cell_castIso_hom _ _ _)

variable (S) in
/-- The action of the products of the monad. -/
def actAt (s : D.hom 0 0) : S.monAt s ≫ S.freeAt s ⟶ S.freeAt s :=
  castCell (((D.right s).map _ _).map S.split.act)
    (by
      refine (congrArg arr ((D.right s).map_comp _ _)).trans ?_
      rw [arr_comp_eq, arr_comp_eq, arr_monAt, arr_freeAt]
      rfl) (S.arr_freeAt s).symm

theorem cell_actAt (s : D.hom 0 0) :
    Cells.cell (actAt S s) = tensorRight D s (Cells.cell S.split.act) :=
  cell_of_cell (cell_castCell _ _ _)

/-- The scalars on the products with an object. -/
def scalarAt (s : D.hom 0 0) : S.monAt (D.tensor S.obj s) ⟶ 𝟙 (D.tensor S.obj s) :=
  castCell (((D.right s).map _ _).map P.scalar)
    (by
      rw [arr_monAt]
      exact (congrArg (rightArr D s) (S.arr_monAt _)).trans (rightArr_rightArr D _ _ _))
    (congrArg arr ((D.right s).map_id _))

theorem cell_scalarAt (s : D.hom 0 0) :
    Cells.cell (P.scalarAt s) = tensorRight D s (Cells.cell P.scalar) :=
  cell_of_cell (cell_castCell _ _ _)

/-- **The scalars of the multiplication.** -/
def scalars : P.multiplication.Scalars where
  mon := S.monAt
  cross := monAtSwap S
  cross_natural η := by
    have h := Cells.cross_natural_right D S.mon η
    rw [Cells.tensorLeft_unit] at h
    rw [cell_monAtSwap, cell_monAtSwap, left_monAt, right_monAt]
    exact h
  cross_comp g h := by
    rw [cell_monAtSwap, cell_monAtSwap, cell_monAtSwap, Cells.cross_comp_right, left_left_unit,
      right_left_unit]
  act := actAt S
  act_swap {s t} g := by
    have h := Cells.cross_natural_left D S.split.act g
    rw [left_left_unit, Cells.cross_comp_left] at h
    change right _ (Cells.cell (actAt S s)) * Cells.cell (freeAtSwap S g).hom =
      left (S.monAt s) (Cells.cell (freeAtSwap S g).hom) *
        right (S.freeAt t) (Cells.cell (monAtSwap S g).hom) * left g (Cells.cell (actAt S t))
    rw [cell_actAt, cell_actAt, cell_freeAtSwap, cell_monAtSwap, left_monAt, right_freeAt]
    exact h
  descend {s t g g'} φ h := S.exists_whiskerLeft_freeAt φ
    ((congrArg (right g · * _) (cell_actAt s).symm).trans
      (h.trans (congrArg (_ * right g' ·) (cell_actAt s))))
  scalar := P.scalarAt
  one_scalar s := by
    have h := congrArg (tensorRight D s) P.left_scalar
    change Cells.cell (monAtSwap S (S.freeAt s)).hom *
      left (S.freeAt s) (Cells.cell (P.scalarAt s)) = Cells.cell (actAt S s)
    rw [map_mul, Cells.tensorRight_crossInv] at h
    rw [cell_monAtSwap, cell_scalarAt, cell_actAt, left_freeAt,
      Algebroid.ModuleHom.cross_of_arr _ (S.arr_freeAt s)]
    refine (congrArg (_ * ·) ((Cells.mapFun_left (D.right s) S.free P.scalar).symm.trans h)).trans
      ?_
    rw [← mul_assoc, Cells.cross_mul_crossInv, one_mul]
  act_unit s := by
    have h := congrArg (tensorRight D s) P.act_unit
    change right (P.mulAt s) (Cells.cell (actAt S _)) * Cells.cell (P.unitAt s).hom =
      left (S.monAt _) (Cells.cell (P.unitAt s).hom) * Cells.cell (P.scalarAt s)
    rw [cell_actAt, cell_unitAt, cell_scalarAt, right_mulAt, left_monAt, Cells.tensorRight_tensor]
    rw [map_mul, map_mul] at h
    refine (congrArg (· * _) (Cells.mapFun_right (D.right s) P.prod
      (((D.right S.obj).map _ _).map S.split.act)).symm).trans (h.trans (congrArg (· * _)
        ((Cells.mapFun_left (D.right s) (S.monAt S.obj) P.unit.hom).trans
          (DFunLike.congr_fun (left_of_arr ?_) _))))
    exact (congrArg (rightArr D s) (S.arr_monAt _)).trans (rightArr_rightArr D _ _ _)

end Product

end SplitAlgebra

end FurtherProofs.MultifusionClassification
