/-
The identity monad as a split algebra.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.FullAlgebroids

/-!
# The trivial split algebra

The identity of the unit of a linear Gray monoid is a commutative monad that splits through the
unit, and its algebroid is trivial.

## Main definitions

* `SplitAlgebra.trivial D`: the identity monad.
* `SplitAlgebra.trivialProduct D`: the identity as its product.

## Main results

* `SplitAlgebra.isTrivial_algebroid`: the algebroid is trivial.
-/

universe w u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction

namespace FurtherProofs.MultifusionClassification.SplitAlgebra

attribute [local instance 1] StrictBicategory.category

open Cells (left right tensorLeft tensorRight mapFun)
open Algebroid.ModuleHom (left_of_arr right_of_arr cell_of_cell)

variable {k : Type w} [Field k] (D : LinearGrayCat.{w, u} k (Fin 1))

/-- The identity monad splits. -/
def trivialSplit {B : Type*} [Bicategory B] (a : B) :
    Codescent (p := 𝟙 a) (λ_ (𝟙 a)).hom (𝟙 _) (𝟙 a) where
  r := 𝟙 a
  ε := (λ_ (𝟙 a)).hom
  s := (λ_ (𝟙 a)).inv
  ψ := λ_ (𝟙 a)
  s_ε := Iso.inv_hom_id _
  one_ψ := by bicategory
  mul_ψ := by bicategory

/-- **The identity monad**, as a split algebra. -/
def trivial : SplitAlgebra D where
  mon := 𝟙 _
  mul := (λ_ _).hom
  one := 𝟙 _
  comm := by rw [Cells.crossInv_id_left, one_mul]
  obj := D.unit 0
  free := 𝟙 _
  split := trivialSplit _

/-- The action of the identity monad. -/
theorem cell_act_trivial : Cells.cell (trivial D).split.act = 1 := by
  have h := congrArg Cells.cell (trivial D).split.act_one
  rw [Cells.cell_comp, Cells.cell_leftUnitor_hom] at h
  refine Eq.trans ?_ h
  change _ = Cells.cell (𝟙 (𝟙 (D.unit 0)) ▷ _) * _
  rw [id_whiskerRight, Cells.cell_id, one_mul]

/-- The free 1-morphism of the trivial split algebra at the unit. -/
theorem arr_freeAt_trivial : arr ((trivial D).freeAt (D.unit 0)) = idArr (D.unit 0) :=
  ((trivial D).arr_freeAt _).trans (rightArr_unit D _)

/-- The identity, as a product. -/
def trivialProd : D.tensor (D.unit 0) (D.unit 0) ⟶ D.unit 0 :=
  castArr (𝟙 (D.unit 0)) (D.unit_tensor _).symm rfl

/-- The identity is a unit. -/
theorem freeAt_comp_trivialProd :
    (trivial D).freeAt (D.unit 0) ≫ trivialProd D = 𝟙 (D.unit 0) :=
  eq_of_arr ((arr_comp_eq _ _).trans ((congrArg₂ hcomp (arr_freeAt_trivial D)
    (arr_castArr _ _ _)).trans (hcomp_id _ _)))

/-- The identity monad acts by identities. -/
theorem monAt_trivial : (trivial D).monAt (D.unit 0) = 𝟙 (D.unit 0) :=
  eq_of_arr (((trivial D).arr_monAt _).trans (rightArr_unit D _))

/-- **The identity as product** of the trivial split algebra. -/
def trivialProduct : (trivial D).Product where
  scalar := eqToHom (monAt_trivial D)
  left_scalar := by
    rw [cell_act_trivial, mul_one]
    refine ((congrArg _ (Cells.cell_eqToHom (monAt_trivial D))).trans (map_one _)).trans ?_
    exact (Cells.crossInv_id_left D (D.unit 0) _).symm
  prod := trivialProd D
  unit := eqToIso (freeAt_comp_trivialProd D)
  act_unit := by
    have h := Cells.cell_eqToHom (freeAt_comp_trivialProd D)
    rw [cell_act_trivial, map_one, map_one, one_mul]
    exact h.trans ((congrArg₂ (· * ·) ((congrArg _ h).trans (map_one _))
      (Cells.cell_eqToHom (monAt_trivial D))).trans (one_mul 1)).symm

/-- The product, with its ends. -/
theorem arr_trivialProd : arr (trivialProduct D).prod = idArr (D.unit 0) :=
  arr_castArr (𝟙 (D.unit 0)) (D.unit_tensor _).symm rfl

/-- The products of the identity with objects are identities. -/
theorem arr_mulAt_trivial (s : D.hom 0 0) : arr ((trivialProduct D).mulAt s) = idArr s :=
  ((trivialProduct D).arr_mulAt s).trans ((congrArg (rightArr D s) (arr_trivialProd D)).trans
    ((rightArr_id D s _).trans (congrArg idArr (D.unit_tensor s))))

/-- The source of the associativity of the identity, with its ends. -/
theorem arr_associator_trivial : arr ((trivialProduct D).mulAt (D.tensor (D.unit 0) (D.unit 0)) ≫
    (trivialProduct D).mulAt (D.unit 0)) = idArr (D.unit 0) :=
  (arr_comp_eq _ _).trans ((congrArg₂ hcomp ((arr_mulAt_trivial D _).trans
    (congrArg idArr (D.unit_tensor _))) (arr_mulAt_trivial D _)).trans (hcomp_id _ _))

/-- The target of the associativity of the identity, with its ends. -/
theorem arr_associator_trivial' : arr (((D.left (D.unit 0)).map _ _).obj
    ((trivialProduct D).mulAt (D.unit 0)) ≫ (trivialProduct D).mulAt (D.unit 0)) =
      idArr (D.unit 0) := by
  have h : leftArr D (D.unit 0) (arr ((trivialProduct D).mulAt (D.unit 0))) = idArr (D.unit 0) :=
    (leftArr_unit D _).trans (arr_mulAt_trivial D _)
  exact (arr_comp_eq _ _).trans ((congrArg₂ hcomp h (arr_mulAt_trivial D _)).trans (hcomp_id _ _))

/-- The associativity of the identity is the identity. -/
theorem associator_trivial : (trivialProduct D).associator.hom =
    eqToHom (eq_of_arr ((arr_associator_trivial D).trans (arr_associator_trivial' D).symm)) := by
  have h (s : D.hom 0 0) : Cells.cell ((trivialProduct D).unitAt s).hom = 1 :=
    ((trivialProduct D).cell_unitAt s).trans ((congrArg _ (Cells.cell_eqToHom
      (freeAt_comp_trivialProd D))).trans (map_one _))
  have h' : Cells.cell (Product.freeAtSwap (trivial D) ((trivialProduct D).mulAt (D.unit 0))).hom =
      1 := (Product.cell_freeAtSwap _).trans (Cells.cross_id_left D _ _)
  have hu : (trivialProduct D).multiplication.IsUnital ((trivialProduct D).mulAt (D.unit 0)) 1 := by
    change left _ 1 * right _ (Cells.cell (Product.freeAtSwap (trivial D) _).hom) *
      left _ (Cells.cell ((trivialProduct D).unitAt _).hom) =
        right _ (Cells.cell ((trivialProduct D).unitAt _).hom) * 1
    rw [h, h, h', map_one, map_one, map_one, map_one, one_mul, one_mul]
  exact Cells.cell_injective (Multiplication.IsUnital.unique
    (trivialProduct D).isUnital_associator ⟨_, rfl⟩
      ((congrArg _ (Cells.cell_eqToHom _)).mpr hu) ⟨_, rfl⟩)

/-- **The algebroid of the trivial split algebra is trivial.** -/
theorem isTrivial_algebroid : (trivialProduct D).algebroid.IsTrivial PUnit.unit where
  eq _ := rfl
  obj := rfl
  mul := arr_trivialProd D
  assoc := (congrArg cell (associator_trivial D)).trans ((cell_eqToHom _).trans
    (congrArg idCell (arr_associator_trivial D)))

end FurtherProofs.MultifusionClassification.SplitAlgebra
