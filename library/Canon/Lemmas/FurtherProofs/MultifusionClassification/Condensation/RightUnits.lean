/-
The free 1-morphism is a unit on the right for the product of a split algebra.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Products
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Endomorphisms

/-!
# Units on the right

A split algebra in a linear Gray monoid is one in the linear Gray monoid with the products in the
other order, and so is its product.

## Main definitions

* `SplitAlgebra.reverse`: a split algebra, for the products in the other order.
* `SplitAlgebra.freeAfter`, `SplitAlgebra.monAfter`: the products of an object with the free
  1-morphism and with the monad.

## Main results

* `SplitAlgebra.Product.exists_rightUnit`: the free 1-morphism is a unit on the right.
* `SplitAlgebra.Product.exists_reverse`: a product, for the products in the other order.
-/

universe w u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)
open Algebroid.ModuleHom (left_of_arr right_of_arr cell_of_cell)
open GrayCategories (reverse)

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- The interchange for the products in the other order. -/
theorem cross_reverse {a a' b b' : D.hom 0 0} (f : a ⟶ a') (g : b ⟶ b') :
    Cells.cross (reverse D) (i := 0) (j := 0) (l := 0) f g = Cells.crossInv D g f := rfl

namespace SplitAlgebra

variable (S : SplitAlgebra D)

/-- A split algebra, for the products in the other order. -/
def reverse : SplitAlgebra (reverse D) where
  mon := S.mon
  mul := S.mul
  one := S.one
  comm := by
    change Cells.cross D S.mon S.mon * Cells.cell S.mul = Cells.cell S.mul
    conv_lhs => rw [← S.comm, ← mul_assoc, Cells.cross_mul_crossInv, one_mul]
  obj := S.obj
  free := S.free
  split := S.split

/-- The product of an object with the free 1-morphism. -/
def freeAfter (s : D.hom 0 0) : s ⟶ D.tensor s S.obj := S.reverse.freeAt s

/-- The product of an object with the monad. -/
def monAfter (s : D.hom 0 0) : s ⟶ s := S.reverse.monAt s

theorem arr_freeAfter (s : D.hom 0 0) : arr (S.freeAfter s) = leftArr D s (arr S.free) :=
  S.reverse.arr_freeAt s

theorem arr_monAfter (s : D.hom 0 0) : arr (S.monAfter s) = leftArr D s (arr S.mon) :=
  S.reverse.arr_monAt s

/-- The two products of the free 1-morphism with itself. -/
def freeFree : S.free ≫ S.freeAfter S.obj ≅ S.free ≫ S.freeAt S.obj :=
  castIso (D.interchange S.free S.free)
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_freeAfter]
      exact congrArg (hcomp · _) (rightArr_unit D (arr S.free)))
    (by
      rw [arr_comp_eq, arr_comp_eq, arr_freeAt]
      exact congrArg (hcomp · _) (leftArr_unit D (arr S.free)))

theorem cell_freeFree : Cells.cell S.freeFree.hom = Cells.cross D S.free S.free :=
  cell_of_cell (cell_castIso_hom _ _ _)

variable {S} (P : S.Product)

/-- The free 1-morphism before the unit on the right. -/
def freeUnit : S.free ≫ S.freeAfter S.obj ≫ P.prod ≅ S.free ≫ 𝟙 S.obj :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso S.freeFree P.prod ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso S.free P.unit

theorem cell_freeUnit : Cells.cell (freeUnit P).hom =
    right P.prod (Cells.cross D S.free S.free) * left S.free (Cells.cell P.unit.hom) := by
  simp only [freeUnit, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Cells.cell_comp, Cells.cell_associator_inv, Cells.cell_associator_hom, one_mul,
    ← Cells.left_cell, ← Cells.right_cell, cell_freeFree]

/-- **The free 1-morphism is a unit on the right** for the product. -/
theorem Product.exists_rightUnit : ∃ ρ : S.freeAfter S.obj ≫ P.prod ≅ 𝟙 S.obj,
    left S.free (Cells.cell ρ.hom) =
      right P.prod (Cells.cross D S.free S.free) * left S.free (Cells.cell P.unit.hom) := by
  obtain ⟨ρ, hρ⟩ := S.exists_iso_free (freeUnit P) (by
    have h₁ := congrArg (right P.prod) (Cells.cross_natural_left D S.split.act S.free)
    have h₂ := congrArg (left S.free) P.act_unit
    have h₃ := Cells.exchange S.freeSwap.inv P.unit.hom
    have e : right (S.freeAfter S.obj) = right (((D.left S.obj).map _ _).obj S.free) :=
      right_of_arr (S.arr_freeAfter S.obj)
    rw [Cells.right_id_cell, cell_freeSwap_inv] at h₃
    rw [Cells.right_id_cell, cell_freeUnit, Cells.right_comp_apply, e]
    simp only [Cells.cross_comp_left, left_left_unit, left_right_unit, Cells.tensorRight_unit,
      Cells.left_comp_apply, Cells.right_comp_apply, Cells.left_right_apply, map_mul, P.left_scalar,
      right_freeAt, mul_assoc] at h₁ h₂ h₃ ⊢
    have a {x y z : Cells (D.hom 0 0)} (e : x * y = z) (w : Cells (D.hom 0 0)) :
        x * (y * w) = z * w := by rw [← mul_assoc, e]
    rw [a h₁]
    simp only [mul_assoc]
    rw [h₂, a h₃.symm]
    simp only [mul_assoc]
    rw [← mul_assoc (Cells.cross D S.mon S.free), Cells.cross_mul_crossInv, one_mul])
  refine ⟨ρ, ?_⟩
  rw [Cells.left_cell, hρ, cell_freeUnit]

variable (S) in
/-- The monad on the right passes the free 1-morphism. -/
def freeSwapAfter : S.free ≫ S.monAfter S.obj ≅ S.mon ≫ S.free := S.reverse.freeSwap

variable (S) in
theorem cell_freeSwapAfter : Cells.cell S.freeSwapAfter.hom = Cells.cross D S.free S.mon :=
  S.reverse.cell_freeSwap

variable (S) in
/-- The action of the monad on the right. -/
def actAfter : S.monAfter S.obj ≫ S.freeAfter S.obj ⟶ S.freeAfter S.obj :=
  Product.actAt S.reverse S.obj

variable (S) in
theorem cell_actAfter :
    Cells.cell S.actAfter = tensorLeft D S.obj (Cells.cell S.split.act) :=
  Product.cell_actAt (S := S.reverse) S.obj

/-- The unit on the right is linear. -/
theorem act_rightUnit {ρ : S.freeAfter S.obj ≫ P.prod ≅ 𝟙 S.obj}
    (hρ : left S.free (Cells.cell ρ.hom) =
      right P.prod (Cells.cross D S.free S.free) * left S.free (Cells.cell P.unit.hom))
    {a : S.monAfter S.obj ⟶ 𝟙 S.obj}
    (ha : left S.free (Cells.cell a) = Cells.cross D S.free S.mon * Cells.cell S.split.act) :
    right P.prod (tensorLeft D S.obj (Cells.cell S.split.act)) * Cells.cell ρ.hom =
      left (S.monAfter S.obj) (Cells.cell ρ.hom) * Cells.cell a := by
  have h₁ := congrArg (right P.prod) (Cells.cross_natural_right D S.free S.split.act)
  have h₂ := Cells.exchange S.split.act P.unit.hom
  have h₃ := Cells.exchange S.freeSwapAfter.hom ρ.hom
  rw [Cells.right_id_cell] at h₂ h₃
  have e : right (S.freeAfter S.obj) = right (((D.left S.obj).map _ _).obj S.free) :=
    right_of_arr (S.arr_freeAfter S.obj)
  rw [← cell_actAfter]
  refine Cells.IsHom.eq_of_left (p := S.free) (fun _ _ => S.split.whiskerLeft_injective)
    (((Cells.isHom_cell S.actAfter).right P.prod).mul (Cells.isHom_cell ρ.hom))
      ((((Cells.isHom_cell ρ.hom).left _).congr (Strict.assoc _ _ _).symm
        (Strict.comp_id _)).mul (Cells.isHom_cell a)) ?_
  simp only [Cells.cross_comp_right, left_left_unit, left_right_unit, Cells.tensorLeft_unit,
    Cells.left_comp_apply, Cells.right_comp_apply, Cells.left_right_apply, map_mul, ha, hρ,
    cell_actAfter, cell_freeSwapAfter, Product.right_freeAt, e, mul_assoc] at h₁ h₂ h₃ ⊢
  have a {x y z : Cells (D.hom 0 0)} (e : x * y = z) (w : Cells (D.hom 0 0)) :
      x * (y * w) = z * w := by rw [← mul_assoc, e]
  rw [a h₁, a h₃]
  simp only [mul_assoc]
  rw [h₂]

/-- **A product of a split algebra**, for the products in the other order. -/
theorem Product.exists_reverse : ∃ P' : S.reverse.Product, P'.prod = P.prod ∧
    left S.free (Cells.cell P'.unit.hom) =
      right P.prod (Cells.cross D S.free S.free) * left S.free (Cells.cell P.unit.hom) := by
  obtain ⟨a, ha⟩ := S.reverse.exists_scalar
  obtain ⟨ρ, hρ⟩ := P.exists_rightUnit
  exact ⟨⟨a, ha, P.prod, ρ, act_rightUnit P hρ (a := a) ha⟩, rfl, hρ⟩

end SplitAlgebra

end FurtherProofs.MultifusionClassification
