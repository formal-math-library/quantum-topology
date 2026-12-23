/-
The coherent algebroid of a split commutative monad on the unit.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.RightUnits
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordClass

/-!
# The algebroid of a split algebra

The object through which a commutative monad on the unit of a linear Gray monoid splits is a
coherent algebroid with one element: its associativity is the unital commutation of the product with
the multiplication.

## Main definitions

* `SplitAlgebra.Product.associator`: the associativity of the product.
* `SplitAlgebra.Product.algebroid`: the algebroid.

## Main results

* `SplitAlgebra.Product.isCoherent_algebroid`, `SplitAlgebra.Product.isSplit_algebroid`: the
  algebroid is coherent and splits.
* `SplitAlgebra.Product.exists_commute`: linear 1-morphisms commute with the multiplications.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)
open Algebroid.ModuleHom (left_of_arr right_of_arr cell_of_cell)

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

namespace SplitAlgebra.Product

variable {S : SplitAlgebra D} (P : S.Product) {s t s' t' : D.hom 0 0}

variable (S) in
/-- The free 1-morphism, multiplied by a product of objects. -/
theorem arr_freeAt_tensor (r s : D.hom 0 0) :
    arr (((D.right s).map _ _).obj (S.freeAt r)) = arr (S.freeAt (D.tensor r s)) :=
  (congrArg (rightArr D s) (S.arr_freeAt r)).trans
    ((rightArr_rightArr D r s _).trans (S.arr_freeAt _).symm)

/-- The multiplication on a product of objects. -/
theorem arr_mulAt_tensor (r s : D.hom 0 0) :
    arr (((D.right s).map _ _).obj (P.mulAt r)) = arr (P.mulAt (D.tensor r s)) :=
  (congrArg (rightArr D s) (P.arr_mulAt r)).trans
    ((rightArr_rightArr D r s _).trans (P.arr_mulAt _).symm)

/-- The products with a 1-morphism commute with the multiplications. -/
theorem isUnital_left (g : s ⟶ t) :
    P.multiplication.IsUnital (((D.left S.obj).map s t).obj g) (Cells.cross D P.prod g) := by
  have h := Cells.cross_natural_left D P.unit.hom g
  rw [Cells.cross_id_left, mul_one, Cells.cross_comp_left,
    Algebroid.cross_of_arr_left (S.arr_freeAt S.obj), Cells.cross_middle,
    left_of_arr (arr_freeAt_tensor S S.obj s)] at h
  change left (S.freeAt _) (Cells.cross D P.prod g) * right (P.mulAt t)
      (Cells.cell (freeAtSwap S (((D.left S.obj).map s t).obj g)).hom) *
        left (((D.left S.obj).map s t).obj g) (Cells.cell (P.unitAt t).hom) =
    right (((D.left S.obj).map s t).obj g) (Cells.cell (P.unitAt s).hom) * 1
  rw [cell_freeAtSwap, cell_unitAt, cell_unitAt, right_mulAt, mul_one, h]

/-- The ends of the commutation of a product with a 1-morphism. -/
theorem isSquare_left (g : s ⟶ t) :
    P.multiplication.IsSquare (((D.left S.obj).map s t).obj g) (Cells.cross D P.prod g) := by
  refine ⟨(castIso (D.interchange P.prod g) ?_ ?_).hom, cell_of_cell (cell_castIso_hom _ _ _)⟩
  · rw [arr_comp_eq, arr_comp_eq]
    exact congrArg (hcomp · _) (P.arr_mulAt s).symm
  · rw [arr_comp_eq, arr_comp_eq]
    exact congrArg₂ hcomp (leftArr_leftArr D S.obj S.obj (arr g)).symm (P.arr_mulAt t).symm

/-- Products with an object respect the ends of commutations. -/
theorem isSquare_tensorRight {g : D.tensor S.obj s ⟶ D.tensor S.obj t} {x : Cells (D.hom 0 0)}
    (hx : P.multiplication.IsSquare g x) (r : D.hom 0 0) (hs : D.tensor s r = s')
    (ht : D.tensor t r = t') {g' : D.tensor S.obj s' ⟶ D.tensor S.obj t'}
    (hg : arr (((D.right r).map _ _).obj g) = arr g') :
    P.multiplication.IsSquare g' (tensorRight D r x) := by
  subst hs ht
  obtain ⟨ν, rfl⟩ := hx
  refine ⟨castCell (((D.right r).map _ _).map ν) ?_ ?_, cell_of_cell (cell_castCell _ _ _)⟩
  · refine (congrArg arr ((D.right r).map_comp _ _)).trans ?_
    rw [arr_comp_eq, arr_comp_eq, hg]
    refine congrArg (hcomp · _) ((P.arr_mulAt_tensor s r))
  · refine (congrArg arr ((D.right r).map_comp _ _)).trans ?_
    rw [arr_comp_eq, arr_comp_eq]
    refine congrArg₂ hcomp ?_ (P.arr_mulAt_tensor t r)
    exact (leftArr_rightArr D S.obj r (arr g)).symm.trans (congrArg (leftArr D S.obj) hg)

/-- Products with an object respect unital commutations. -/
theorem isUnital_tensorRight {g : D.tensor S.obj s ⟶ D.tensor S.obj t} {x : Cells (D.hom 0 0)}
    (hx : P.multiplication.IsUnital g x) (hx' : P.multiplication.IsSquare g x) (r : D.hom 0 0)
    (hs : D.tensor s r = s') (ht : D.tensor t r = t')
    {g' : D.tensor S.obj s' ⟶ D.tensor S.obj t'}
    (hg : arr (((D.right r).map _ _).obj g) = arr g') :
    P.multiplication.IsUnital g' (tensorRight D r x) := by
  subst hs ht
  obtain ⟨ν, rfl⟩ := hx'
  have h : left (S.freeAt (D.tensor S.obj s)) (Cells.cell ν) * right (P.mulAt t)
      (Cells.cell (freeAtSwap S g).hom) * left g (Cells.cell (P.unitAt t).hom) =
    right g (Cells.cell (P.unitAt s).hom) * 1 := hx
  change left (S.freeAt (D.tensor S.obj (D.tensor s r))) (tensorRight D r (Cells.cell ν)) *
      right (P.mulAt (D.tensor t r)) (Cells.cell (freeAtSwap S g').hom) *
        left g' (Cells.cell (P.unitAt (D.tensor t r)).hom) =
    right g' (Cells.cell (P.unitAt (D.tensor s r)).hom) * 1
  have h' := congrArg (tensorRight D r) h
  have e₁ : left (((D.right r).map _ _).obj (S.freeAt (D.tensor S.obj s))) =
      left (S.freeAt (D.tensor S.obj (D.tensor s r))) :=
    left_of_arr ((arr_freeAt_tensor S _ r).trans
      (congrArg (fun x => arr (S.freeAt x)) (D.tensor_assoc _ _ _)))
  rw [map_mul, map_mul, map_mul, map_one, Cells.mapFun_left, Cells.mapFun_right, Cells.mapFun_left,
    Cells.mapFun_right, left_of_arr hg, right_of_arr hg, e₁,
    right_of_arr (P.arr_mulAt_tensor t r), ← Cells.mapFun_cell, ← Cells.mapFun_cell,
    ← Cells.mapFun_cell, ← Cells.mapFun_cell, cell_freeAtSwap, cell_unitAt, cell_unitAt,
    Cells.tensorRight_cross,
    Algebroid.ModuleHom.cross_of_arr _ hg] at h'
  rw [cell_freeAtSwap, cell_unitAt, cell_unitAt, Cells.tensorRight_tensor,
    Cells.tensorRight_tensor]
  exact h'

/-- The associativity of the product: the unital commutation of the multiplication on the unit. -/
theorem exists_associator : ∃ ν : P.mulAt (D.tensor S.obj (D.unit 0)) ≫ P.mulAt (D.unit 0) ≅
    ((D.left S.obj).map _ _).obj (P.mulAt (D.unit 0)) ≫ P.mulAt (D.unit 0),
      P.multiplication.IsUnital (P.mulAt (D.unit 0)) (Cells.cell ν.hom) :=
  (P.scalars.isLinear_mul (D.unit 0)).exists_isUnital

/-- The associativity of the product. -/
noncomputable def associator : P.mulAt (D.tensor S.obj (D.unit 0)) ≫ P.mulAt (D.unit 0) ≅
    ((D.left S.obj).map _ _).obj (P.mulAt (D.unit 0)) ≫ P.mulAt (D.unit 0) :=
  P.exists_associator.choose

/-- The multiplication on the unit, with its ends. -/
theorem arr_mulAt_unit : arr (P.mulAt (D.unit 0)) = arr P.prod :=
  (P.arr_mulAt _).trans (rightArr_unit D _)

/-- The associativity of the product is unital. -/
theorem isUnital_associator :
    P.multiplication.IsUnital (P.mulAt (D.unit 0)) (Cells.cell P.associator.hom) :=
  P.exists_associator.choose_spec

/-- The multiplication on an object, as a product. -/
theorem arr_mulAt_mulAt (r : D.hom 0 0) :
    arr (((D.right r).map _ _).obj (P.mulAt (D.unit 0))) = arr (P.mulAt r) :=
  (P.arr_mulAt_tensor _ r).trans (congrArg (fun x => arr (P.mulAt x)) (D.unit_tensor r))

/-- The associativity on an object is unital. -/
theorem isUnital_mulAt (r : D.hom 0 0) :
    P.multiplication.IsUnital (P.mulAt r) (tensorRight D r (Cells.cell P.associator.hom)) :=
  P.isUnital_tensorRight P.isUnital_associator ⟨_, rfl⟩ r
    ((D.tensor_assoc _ _ _).trans (congrArg _ (D.unit_tensor r))) (D.unit_tensor r)
      (P.arr_mulAt_mulAt r)

/-- The ends of the associativity on an object. -/
theorem isSquare_mulAt (r : D.hom 0 0) :
    P.multiplication.IsSquare (P.mulAt r) (tensorRight D r (Cells.cell P.associator.hom)) :=
  P.isSquare_tensorRight ⟨_, rfl⟩ r ((D.tensor_assoc _ _ _).trans (congrArg _ (D.unit_tensor r)))
    (D.unit_tensor r) (P.arr_mulAt_mulAt r)

/-- **The object through which the monad splits is an algebroid** with one element. -/
noncomputable def algebroid : Algebroid D PUnit.{u + 1} where
  obj _ _ := S.obj
  mul _ _ _ := arr P.prod
  assoc _ _ _ _ := cell P.associator.hom
  mul_left _ _ _ := rfl
  mul_right _ _ _ := rfl
  assoc_dom _ _ _ _ := by
    refine (arr_comp_eq _ _).trans (congrArg₂ hcomp ((P.arr_mulAt _).trans ?_) P.arr_mulAt_unit)
    exact congrArg (rightArr D · (arr P.prod)) (D.tensor_unit S.obj)
  assoc_cod _ _ _ _ := by
    refine (arr_comp_eq _ _).trans (congrArg₂ hcomp ?_ P.arr_mulAt_unit)
    exact congrArg (leftArr D S.obj) P.arr_mulAt_unit
  isIso_assoc _ _ _ _ := inferInstanceAs (IsIso P.associator.hom)

/-- **Unital commutations are associative**, and conversely. -/
theorem isUnital_iff {g : D.tensor S.obj s ⟶ D.tensor S.obj t}
    (ν : P.mulAt s ≫ g ≅ ((D.left S.obj).map _ _).obj g ≫ P.mulAt t) :
    P.multiplication.IsUnital g (Cells.cell ν.hom) ↔
      left (P.mulAt (D.tensor S.obj s)) (Cells.cell ν.hom) *
          (right (P.mulAt t) (Cells.cross D P.prod g) *
            left (((D.left S.obj).map _ _).obj (((D.left S.obj).map _ _).obj g))
              (tensorRight D t (Cells.cell P.associator.hom))) =
        right g (tensorRight D s (Cells.cell P.associator.hom)) *
          (left (((D.left S.obj).map _ _).obj (P.mulAt s)) (Cells.cell ν.hom) *
            right (P.mulAt t) (tensorLeft D S.obj (Cells.cell ν.hom))) := by
  have h := P.multiplication.isUnital_iff (s := s) (t := t) (g := g) ν (P.isUnital_mulAt s)
    (P.isUnital_mulAt t) (P.isUnital_left g) (P.isSquare_mulAt s) (P.isSquare_mulAt t)
      (P.isSquare_left g)
  exact h

/-- Linear 1-morphisms commute with the multiplications. -/
theorem exists_commute {g : D.tensor S.obj s ⟶ D.tensor S.obj t} (hg : P.scalars.IsLinear g) :
    ∃ ν : P.mulAt s ≫ g ≅ ((D.left S.obj).map _ _).obj g ≫ P.mulAt t,
      left (P.mulAt (D.tensor S.obj s)) (Cells.cell ν.hom) *
          (right (P.mulAt t) (Cells.cross D P.prod g) *
            left (((D.left S.obj).map _ _).obj (((D.left S.obj).map _ _).obj g))
              (tensorRight D t (Cells.cell P.associator.hom))) =
        right g (tensorRight D s (Cells.cell P.associator.hom)) *
          (left (((D.left S.obj).map _ _).obj (P.mulAt s)) (Cells.cell ν.hom) *
            right (P.mulAt t) (tensorLeft D S.obj (Cells.cell ν.hom))) := by
  obtain ⟨ν, hν⟩ : ∃ ν : P.mulAt s ≫ g ≅ ((D.left S.obj).map _ _).obj g ≫ P.mulAt t,
    P.multiplication.IsUnital g (Cells.cell ν.hom) := hg.exists_isUnital
  exact ⟨ν, (P.isUnital_iff ν).1 hν⟩

/-- The unit on the right is compatible with the associativity. -/
theorem associator_rightUnit (ρ : S.freeAfter S.obj ≫ P.prod ≅ 𝟙 S.obj) :
    left (leftArr D S.obj (leftArr D S.obj (arr S.free))).hom (Cells.cell P.associator.hom) *
        right P.prod (tensorLeft D S.obj (Cells.cell ρ.hom)) =
      right P.prod (Cells.crossInv D P.prod S.free) * left P.prod (Cells.cell ρ.hom) := by
  let f : D.unit 0 ⟶ D.tensor S.obj (D.unit 0) := castArr S.free rfl (D.tensor_unit S.obj).symm
  have hf : arr f = arr S.free := arr_castArr _ _ _
  let κ : ((D.left S.obj).map _ _).obj f ≫ P.mulAt (D.unit 0) ⟶ ((D.left S.obj).map _ _).obj
      (𝟙 (D.unit 0)) := castCell ρ.hom
    ((arr_comp_eq _ _).trans ((congrArg₂ hcomp ((S.arr_freeAfter S.obj).trans
      (congrArg (leftArr D S.obj) hf.symm)) P.arr_mulAt_unit.symm).trans (arr_comp_eq _ _).symm))
    (by
      refine Eq.trans ?_ (congrArg arr ((D.left S.obj).map_id (D.unit 0))).symm
      exact congrArg idArr (D.tensor_unit S.obj).symm)
  have hκ : Cells.cell κ = Cells.cell ρ.hom := cell_of_cell (cell_castCell _ _ _)
  have h := Multiplication.IsUnital.natural
    ((P.isUnital_left f).comp P.isUnital_associator ⟨_, rfl⟩)
    (Multiplication.IsSquare.comp (P.isSquare_left f) ⟨_, rfl⟩) (P.isUnital_left (𝟙 (D.unit 0)))
      (P.isSquare_left _) κ
  replace h : left (P.mulAt (D.unit 0)) (Cells.cell κ) * Cells.cross D P.prod (𝟙 (D.unit 0)) =
      right (P.mulAt (D.unit 0)) (Cells.cross D P.prod f) *
          left (((D.left S.obj).map _ _).obj (((D.left S.obj).map _ _).obj f))
            (Cells.cell P.associator.hom) *
        right (P.mulAt (D.unit 0)) (tensorLeft D S.obj (Cells.cell κ)) := h
  have e : left (((D.left S.obj).map _ _).obj (((D.left S.obj).map _ _).obj f)) =
      left (leftArr D S.obj (leftArr D S.obj (arr S.free))).hom :=
    left_of_arr (congrArg (fun p => leftArr D S.obj (leftArr D S.obj p)) hf)
  rw [Cells.cross_id_right, mul_one, hκ, left_of_arr P.arr_mulAt_unit,
    right_of_arr P.arr_mulAt_unit, e, Algebroid.ModuleHom.cross_of_arr _ hf, mul_assoc] at h
  rw [h, ← mul_assoc, ← map_mul, Cells.crossInv_mul_cross, map_one, one_mul]

/-- The algebroid is coherent. -/
theorem isCoherent_algebroid : P.algebroid.IsCoherent where
  pentagon _ _ _ _ _ := by
    have h := (P.isUnital_iff P.associator).1 P.isUnital_associator
    change right P.prod (tensorRight D S.obj (Cells.cell P.associator.hom)) *
        left (rightArr D S.obj (leftArr D S.obj (arr P.prod))).hom
          (Cells.cell P.associator.hom) *
        right P.prod (tensorLeft D S.obj (Cells.cell P.associator.hom)) =
      left (rightArr D S.obj (rightArr D S.obj (arr P.prod))).hom (Cells.cell P.associator.hom) *
        right P.prod (Cells.cross D P.prod P.prod) *
        left (leftArr D S.obj (leftArr D S.obj (arr P.prod))).hom (Cells.cell P.associator.hom)
    have e₀ : right (P.mulAt (D.unit 0)) = right P.prod := right_of_arr P.arr_mulAt_unit
    have e₁ : arr (P.mulAt (D.tensor S.obj (D.unit 0))) = rightArr D S.obj (arr P.prod) :=
      (P.arr_mulAt _).trans (congrArg (rightArr D · _) (D.tensor_unit S.obj))
    have e₂ : left (((D.left S.obj).map _ _).obj (P.mulAt (D.tensor S.obj (D.unit 0)))) =
        left (rightArr D S.obj (leftArr D S.obj (arr P.prod))).hom :=
      left_of_arr ((congrArg (leftArr D S.obj) e₁).trans (leftArr_rightArr D S.obj S.obj _))
    have e₃ : left (P.mulAt (D.tensor S.obj (D.tensor S.obj (D.unit 0)))) =
        left (rightArr D S.obj (rightArr D S.obj (arr P.prod))).hom := by
      refine left_of_arr ((P.arr_mulAt _).trans (Eq.trans ?_ (rightArr_rightArr D _ _ _).symm))
      rw [D.tensor_unit]
    have e₄ : left (((D.left S.obj).map _ _).obj (((D.left S.obj).map _ _).obj
        (P.mulAt (D.unit 0)))) = left (leftArr D S.obj (leftArr D S.obj (arr P.prod))).hom :=
      left_of_arr (congrArg (fun p => leftArr D S.obj (leftArr D S.obj p)) P.arr_mulAt_unit)
    have e₅ : tensorRight (i := 0) D (D.tensor S.obj (D.unit 0)) = tensorRight D S.obj :=
      congrArg (fun c => tensorRight D c) (D.tensor_unit S.obj)
    rw [e₀, e₂, e₃, e₄, e₅, Cells.tensorRight_unit,
      Algebroid.ModuleHom.cross_of_arr _ P.arr_mulAt_unit] at h
    rw [mul_assoc, mul_assoc]
    exact h.symm
  exists_unit _ := by
    obtain ⟨ρ, -⟩ := P.exists_rightUnit
    refine ⟨S.free, fun _ => cell ρ.hom, fun _ => ⟨?_, rfl, inferInstanceAs (IsIso ρ.hom)⟩,
      fun _ _ => P.associator_rightUnit ρ, fun _ => ⟨cell P.unit.hom,
        inferInstanceAs (IsIso P.unit.hom), rfl, ?_⟩⟩
    · exact (arr_comp_eq _ _).trans (congrArg (hcomp · _) (S.arr_freeAfter S.obj))
    · exact (arr_comp_eq _ _).trans (congrArg (hcomp · _) (S.arr_freeAt S.obj))

/-- The algebroid splits. -/
theorem isSplit_algebroid : P.algebroid.IsSplit := fun _ _ _ =>
  ⟨S.freeAt S.obj, ⟨Retract.ofIso (P.unit.symm ≪≫ whiskerLeftIso _ (eqToIso (eq_of_arr (by
    exact (arr_castArr _ _ _).symm))))⟩⟩

end SplitAlgebra.Product

end FurtherProofs.MultifusionClassification
