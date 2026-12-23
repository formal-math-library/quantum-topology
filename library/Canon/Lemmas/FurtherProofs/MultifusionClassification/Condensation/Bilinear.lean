/-
Bilinear 1-morphisms are transformations of words of free modules over split algebras.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Reverse
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Values

/-!
# Bilinear 1-morphisms

Let `P i` be products of some split algebras.  The transformations between words of free modules
over them are the 1-morphisms that are linear on the left and on the right.

## Main definitions

* `SplitAlgebra.family P`: the free modules over the split algebras.
* `SplitAlgebra.valueOf b`: the value of a homomorphism `b` at the unit.
* `SplitAlgebra.rightArrow hc hd b`: the value, between products.

## Main results

* `SplitAlgebra.isLinearRight_app`: transformations are linear on the right.
* `SplitAlgebra.exists_trans`: homomorphisms that are linear on the right are transformations.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.SplitAlgebra

open Cells (left right tensorLeft tensorRight mapFun)
attribute [local instance 1] StrictBicategory.category

open Algebroid.ModuleHom (left_of_arr right_of_arr cell_of_cell component)

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type}
  {S : ι → SplitAlgebra D} (P : ∀ i, (S i).Product)

/-- The free modules over some split algebras. -/
noncomputable abbrev family : ActedFamily.{w, u} k ι (D.hom 0 0) :=
  moduleFamily (G := fun _ => PUnit.{u + 1}) (A := fun i => (P i).algebroid)
    fun i => (P i).isCoherent_algebroid

variable {P} {i j : ι} {U V : (family P).Fun i j}

/-- Words of free modules over split algebras. -/
abbrev IsWord (U : (family P).Fun i j) : Prop :=
  Algebroid.IsWord (G := fun _ => PUnit.{u + 1}) (A := fun i => (P i).algebroid)
    (fun i => (P i).isCoherent_algebroid) U

abbrev IsCore (U : (family P).Fun i j) (c : D.hom 0 0) : Prop :=
  Algebroid.IsCore (G := fun _ => PUnit.{u + 1}) (A := fun i => (P i).algebroid)
    (hA := fun i => (P i).isCoherent_algebroid) U c

/-- The free module of rank one. -/
abbrev rankOne (P : ∀ i, (S i).Product) (i : ι) : (family P).hom i := (PUnit.unit, D.unit 0)

/-- The value of a 1-morphism at the unit. -/
def valueOf (b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j)) :
    (P i).algebroid.value (U.obj (rankOne P j)) ⟨⟩ ⟶
      (P i).algebroid.value (V.obj (rankOne P j)) ⟨⟩ :=
  Algebroid.ModuleHom.app b ⟨⟩

/-- The value of an isomorphism at the unit. -/
noncomputable def valueIso {X Y : (family P).hom i} {p q : X ⟶ Y} (e : p ≅ q) :
    Algebroid.ModuleHom.app p ⟨⟩ ≅ Algebroid.ModuleHom.app q ⟨⟩ where
  hom := component e.hom ⟨⟩
  inv := component e.inv ⟨⟩
  hom_inv_id := congrArg (component · ⟨⟩) e.hom_inv_id
  inv_hom_id := congrArg (component · ⟨⟩) e.inv_hom_id

variable {c d : D.hom 0 0}

/-- The value of a word at the unit, as a product. -/
theorem value_eq (hc : IsCore U c) : (P i).algebroid.value (U.obj (rankOne P j)) ⟨⟩ =
    D.tensor c (S j).obj :=
  (Algebroid.IsCore.value_eq hc (rankOne P j)).trans (congrArg (D.tensor c) (D.tensor_unit _))

/-- The value of a 1-morphism at the unit, between products. -/
noncomputable def rightArrow (hc : IsCore U c) (hd : IsCore V d)
    (b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j)) :
    D.tensor c (S j).obj ⟶ D.tensor d (S j).obj :=
  castArr (valueOf b) (value_eq hc) (value_eq hd)

theorem arr_rightArrow (hc : IsCore U c) (hd : IsCore V d)
    (b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j)) :
    arr (rightArrow hc hd b) = arr (valueOf b) := arr_castArr _ _ _

/-- The free module on the value of the free module of rank one. -/
noncomputable abbrev evalSource (P : ∀ i, (S i).Product) (j : ι) : (family P).hom j :=
  (PUnit.unit, (P j).algebroid.value (rankOne P j) ⟨⟩)

/-- The evaluation of the free module of rank one. -/
noncomputable def eval (P : ∀ i, (S i).Product) (j : ι) : evalSource P j ⟶ rankOne P j :=
  Algebroid.evaluation (P j).isCoherent_algebroid (rankOne P j) ⟨⟩

/-- The value of a word at the evaluation. -/
noncomputable abbrev mapEval (U : (family P).Fun i j) :
    U.obj (evalSource P j) ⟶ U.obj (rankOne P j) :=
  (U.fn.map (evalSource P j) (rankOne P j)).obj (eval P j)

/-- The value of a word at the evaluation, with its ends. -/
theorem arr_mapEval (hc : IsCore U c) :
    arr (Algebroid.ModuleHom.app (mapEval U) ⟨⟩) = leftArr D c (arr (P j).prod) :=
  (Algebroid.IsCore.arr_app hc (eval P j)).trans (congrArg (leftArr D c)
    (((P j).arr_action (rankOne P j) ⟨⟩ ⟨⟩).trans (P j).arr_mulAt_unit))

variable (P' : ∀ i, (S i).reverse.Product) (hP : ∀ i, (P' i).prod = (P i).prod)

include hP in
/-- The multiplication on the right, with its ends. -/
theorem arr_mulRight (j : ι) (c : D.hom 0 0) :
    arr ((P' j).mulRight c) = leftArr D c (arr (P j).prod) :=
  ((P' j).arr_mulAt c).trans (congrArg (fun p => leftArr D c (arr p)) (hP j))

/-- The commutation of the value of a 1-morphism with the multiplications on the right. -/
noncomputable def commuteRight (hc : IsCore U c) (hd : IsCore V d)
    {b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j)}
    {b₁ : U.obj (evalSource P j) ⟶ V.obj (evalSource P j)}
    (h : arr (Algebroid.ModuleHom.app b₁ ⟨⟩) = rightArr D (S j).obj (arr (valueOf b)))
    (e : b₁ ≫ mapEval V ≅ mapEval U ≫ b) :
    (P' j).mulRight c ≫ rightArrow hc hd b ≅
      ((D.right (S j).obj).map _ _).obj (rightArrow hc hd b) ≫ (P' j).mulRight d :=
  castIso (valueIso e).symm
    (by
      refine (arr_comp_eq _ _).trans (Eq.trans (congrArg₂ hcomp ?_ ?_) (arr_comp_eq _ _).symm)
      · exact (arr_mapEval hc).trans (arr_mulRight P' hP j c).symm
      · exact (arr_rightArrow hc hd b).symm)
    (by
      refine (arr_comp_eq _ _).trans (Eq.trans (congrArg₂ hcomp ?_ ?_) (arr_comp_eq _ _).symm)
      · exact h.trans (congrArg (rightArr D (S j).obj) (arr_rightArrow hc hd b).symm)
      · exact (arr_mapEval hd).trans (arr_mulRight P' hP j d).symm)

/-- The components of a transformation at the value of the free module of rank one. -/
theorem arr_app_evalSource (F : ActedFamily.Trans U V) :
    arr (Algebroid.ModuleHom.app (F.app (evalSource P j)) ⟨⟩) =
      rightArr D (S j).obj (arr (valueOf (F.app (rankOne P j)))) :=
  (Algebroid.arr_app_free F (evalSource P j) PUnit.unit).trans
    (congrArg (rightArr D · _) (D.tensor_unit _))

include hP in
/-- **Transformations are linear on the right.** -/
theorem isLinearRight_app (hc : IsCore U c) (hd : IsCore V d) (F : ActedFamily.Trans U V) :
    (P' j).IsLinearRight (rightArrow hc hd (F.app (rankOne P j))) :=
  Multiplication.Scalars.isLinear_of_commutes
    (commuteRight P' hP hc hd (arr_app_evalSource F) (F.nat (eval P j)))

include hP in
/-- Commutations with the multiplications on the right are maps of modules. -/
theorem exists_evalIso (hc : IsCore U c) (hd : IsCore V d)
    {b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j)}
    {b₁ : U.obj (evalSource P j) ⟶ V.obj (evalSource P j)}
    (h : arr (Algebroid.ModuleHom.app b₁ ⟨⟩) = rightArr D (S j).obj (arr (valueOf b)))
    (ν : (P' j).mulRight c ≫ rightArrow hc hd b ≅
      ((D.right (S j).obj).map _ _).obj (rightArrow hc hd b) ≫ (P' j).mulRight d) :
    ∃ e : b₁ ≫ mapEval V ≅ mapEval U ≫ b,
      Cells.cell (component e.hom ⟨⟩) = Cells.cell ν.inv := by
  have h₁ : arr (((D.right (S j).obj).map _ _).obj (rightArrow hc hd b) ≫ (P' j).mulRight d) =
      arr (Algebroid.ModuleHom.app (b₁ ≫ mapEval V) ⟨⟩) := by
    refine (arr_comp_eq _ _).trans (Eq.trans (congrArg₂ hcomp ?_ ?_) (arr_comp_eq _ _).symm)
    · exact (congrArg (rightArr D (S j).obj) (arr_rightArrow hc hd b)).trans h.symm
    · exact (arr_mulRight P' hP j d).trans (arr_mapEval hd).symm
  have h₂ : arr ((P' j).mulRight c ≫ rightArrow hc hd b) =
      arr (Algebroid.ModuleHom.app (mapEval U ≫ b) ⟨⟩) := by
    refine (arr_comp_eq _ _).trans (Eq.trans (congrArg₂ hcomp ?_ ?_) (arr_comp_eq _ _).symm)
    · exact (arr_mulRight P' hP j c).trans (arr_mapEval hc).symm
    · exact arr_rightArrow hc hd b
  obtain ⟨e, he⟩ := Product.exists_iso (P := P i) (p := b₁ ≫ mapEval V) (q := mapEval U ≫ b)
    (castIso ν.symm h₁ h₂)
  exact ⟨e, (congrArg Cells.cell he).trans (cell_of_cell (cell_castIso_hom _ _ _))⟩

/-- The products of a 1-morphism with objects. -/
noncomputable def multiple (b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j))
    (X : (family P).hom j) : U.obj X ⟶ V.obj X :=
  Algebroid.multiple (G := fun _ => PUnit.{u + 1}) (fun _ => b) X

theorem arr_multiple (b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j)) (X : (family P).hom j) :
    arr (Algebroid.ModuleHom.app (multiple b X) ⟨⟩) = rightArr D X.2 (arr (valueOf b)) :=
  (congrArg (mapArr (Algebroid.valueFun (P i).isCoherent_algebroid ⟨⟩))
    (Algebroid.arr_multiple (G := fun _ => PUnit.{u + 1}) (fun _ => b) X)).trans
      (Algebroid.ModuleHom.arr_actApp X.2 b ⟨⟩)

theorem arr_multiple_evalSource (b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j)) :
    arr (Algebroid.ModuleHom.app (multiple b (evalSource P j)) ⟨⟩) =
      rightArr D (S j).obj (arr (valueOf b)) :=
  (arr_multiple b (evalSource P j)).trans (congrArg (rightArr D · _) (D.tensor_unit _))

/-- The values of the naturality of the evaluation under a word. -/
theorem cell_evalSwap (hc : IsCore U c) :
    mapFun (Algebroid.valueFun (P i).isCoherent_algebroid ⟨⟩) (mapFun U.fn (Cells.cell
      (B := (family P).hom j) (Algebroid.evalSwap (P j).isCoherent_algebroid (eval P j) ⟨⟩).hom)) =
        tensorLeft D c (Cells.cell (P j).associator.hom) := by
  refine (Algebroid.IsCore.cell_component hc
    (Algebroid.evalSwap (P j).isCoherent_algebroid (eval P j) ⟨⟩).hom).trans (congrArg _ ?_)
  exact (Algebroid.cell_evaluation_nat (P j).isCoherent_algebroid (rankOne P j) ⟨⟩ ⟨⟩ ⟨⟩).trans
    (Cells.tensorRight_unit D _)

include hP in
/-- **Right linear homomorphisms are transformations.** -/
theorem exists_trans (hU : IsWord U) (hV : IsWord V) (hc : IsCore U c) (hd : IsCore V d)
    {b : U.obj (rankOne P j) ⟶ V.obj (rankOne P j)}
    (hb : (P' j).IsLinearRight (rightArrow hc hd b)) :
    ∃ F : ActedFamily.Trans U V, F.app (rankOne P j) = b := by
  obtain ⟨ν, hν⟩ := hb.exists_commute (P j) (P' j) (hP j)
  obtain ⟨e, he⟩ := exists_evalIso P' hP hc hd (arr_multiple_evalSource b) ν
  have h : Algebroid.IsAssociative (G := fun _ => PUnit.{u + 1}) (A := fun i => (P i).algebroid)
      (hA := fun i => (P i).isCoherent_algebroid) (i := i) (j := j) (U := U) (V := V)
        (fun _ => b) (fun _ _ => e) := by
    intro l m n g
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_).trans
      (hν.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_).symm)
    · refine (DFunLike.congr_fun (right_of_arr ((arr_mapEval hd).trans
        (arr_mulRight P' hP j d).symm)) _).trans (congrArg _ ((congrArg _ he).trans ?_))
      exact congrArg (fun x => tensorRight D x _) (D.tensor_unit _)
    · refine (congrArg _ he).trans (DFunLike.congr_fun (left_of_arr ?_) _)
      refine (Algebroid.IsCore.arr_app hc _).trans ((congrArg (leftArr D c)
        (((P j).arr_action (evalSource P j) ⟨⟩ ⟨⟩).trans ((P j).arr_mulAt _))).trans ?_)
      refine (congrArg (fun x => leftArr D c (rightArr D x _)) (D.tensor_unit _)).trans ?_
      exact (leftArr_rightArr D c (S j).obj _).trans
        (congrArg (rightArr D (S j).obj) (arr_mulRight P' hP j c).symm)
    · exact (congrArg _ (cell_evalSwap hc)).trans
        (DFunLike.congr_fun (right_of_arr (arr_rightArrow hc hd b).symm) _)
    · refine (congrArg _ (cell_evalSwap hd)).trans (DFunLike.congr_fun (left_of_arr ?_) _)
      refine (arr_multiple b (PUnit.unit, (P j).algebroid.value (evalSource P j) ⟨⟩)).trans ?_
      refine (congrArg (fun x => rightArr D (D.tensor (S j).obj x) _) (D.tensor_unit _)).trans ?_
      refine (rightArr_rightArr D (S j).obj (S j).obj _).symm.trans ?_
      exact congrArg (fun p => rightArr D (S j).obj (rightArr D (S j).obj p))
        (arr_rightArrow hc hd b).symm
    · refine (DFunLike.congr_fun (right_of_arr ((arr_mapEval hd).trans
        (arr_mulRight P' hP j d).symm)) _).trans (congrArg _ ?_)
      exact (Algebroid.cross_of_arr_left (arr_rightArrow hc hd b).symm _).trans
        (Algebroid.ModuleHom.cross_of_arr _
          (((P j).arr_action (rankOne P j) ⟨⟩ ⟨⟩).trans (P j).arr_mulAt_unit))
    · refine (congrArg _ he).trans (DFunLike.congr_fun (left_of_arr ?_) _)
      refine (Algebroid.IsCore.arr_app hc _).trans ((congrArg (fun p => leftArr D c
        (leftArr D (S j).obj p)) (((P j).arr_action (rankOne P j) ⟨⟩ ⟨⟩).trans
          (P j).arr_mulAt_unit)).trans ?_)
      exact (leftArr_leftArr D c (S j).obj _).trans (arr_mulRight P' hP j _).symm
  obtain ⟨F, hF, -⟩ := Algebroid.exists_trans (G := fun _ => PUnit.{u + 1})
    (A := fun i => (P i).algebroid) (hA := fun i => (P i).isCoherent_algebroid) hU hV h
  exact ⟨F, hF ⟨⟩⟩

end FurtherProofs.MultifusionClassification.SplitAlgebra
