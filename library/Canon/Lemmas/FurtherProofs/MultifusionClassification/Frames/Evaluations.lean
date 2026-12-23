/-
Evaluations of free left modules over an algebroid.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FreeModules

/-!
# Evaluations of free left modules

The action on a free left module `X` over an algebroid is a homomorphism to `X` from the free left
module on a value of `X`.  It is natural in `X`.

## Main definitions

* `Algebroid.evaluation hA X g`: the homomorphism from the free left module on the value at `g`.
* `Algebroid.evalSwap hA p g`: it is natural.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun left_comp_apply right_comp_apply
  left_right_apply)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}
  {A : Algebroid D G}

/-- The commutation of the evaluation with the actions. -/
noncomputable def evalNat (X : G × D.hom 0 0) (g h j : G) :
    A.action (g, A.value X g) h j ≫ A.action X h g ≅
      ((D.left (A.obj h j)).map _ _).obj (A.action X j g) ≫ A.action X h j :=
  haveI := A.isIso_assoc h j g X.1
  castIso (((D.right X.2).map _ _).mapIso (asIso (A.assoc h j g X.1).hom))
    ((congrArg (rightArr D X.2) (A.arr_dom_assoc h j g X.1)).trans
      ((congrArg arr ((D.right X.2).map_comp _ _)).trans ((arr_comp_eq _ _).trans
        ((congrArg₂ hcomp ((rightArr_rightArr D (A.obj g X.1) X.2 (arr (A.mulHom h j g))).trans
          (A.arr_action (g, A.value X g) h j).symm) (A.arr_action X h g).symm).trans
            (arr_comp_eq _ _).symm))))
    ((congrArg (rightArr D X.2) (A.arr_cod_assoc h j g X.1)).trans
      ((congrArg arr ((D.right X.2).map_comp _ _)).trans ((arr_comp_eq _ _).trans
        ((congrArg₂ hcomp ((leftArr_rightArr D (A.obj h j) X.2 (arr (A.mulHom j g X.1))).symm.trans
          (congrArg (leftArr D (A.obj h j)) (A.arr_action X j g).symm))
            (A.arr_action X h j).symm).trans (arr_comp_eq _ _).symm))))

/-- The commutation of the evaluation with the actions, in words. -/
theorem cell_evalNat (X : G × D.hom 0 0) (g h j : G) :
    Cells.cell (A.evalNat X g h j).hom = A.associator X h j g :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- Tensoring on the right preserves whiskering on the left. -/
theorem tensorRight_left {s : D.hom 0 0} {p : Quiver.Total (D.hom 0 0)} {θ : Cell (D.hom 0 0)}
    {a b : D.hom 0 0} {f : a ⟶ b} (h : p.right = θ.src) (h' : rightArr D s p = arr f) :
    tensorRight D s (left p.hom (Cells.cell θ.hom)) =
      left f (tensorRight D s (Cells.cell θ.hom)) :=
  (mapFun_left_of_eq (D.right s) h p.hom θ.hom).trans (DFunLike.congr_fun (left_of_arr h') _)

/-- Tensoring on the right preserves whiskering on the right. -/
theorem tensorRight_right {s : D.hom 0 0} {p : Quiver.Total (D.hom 0 0)} {a b b' c : D.hom 0 0}
    {u v : a ⟶ b} {θ : u ⟶ v} {f : b' ⟶ c} (h : b = p.left) (h' : rightArr D s p = arr f) :
    tensorRight D s (right p.hom (Cells.cell θ)) = right f (tensorRight D s (Cells.cell θ)) :=
  (mapFun_right_of_eq (D.right s) h p.hom θ).trans (DFunLike.congr_fun (right_of_arr h') _)

/-- The evaluation at `g` of a free left module: the action on its value there. -/
noncomputable def evaluation (hA : A.IsCoherent) (X : G × D.hom 0 0) (g : G) :
    A.ModuleHom (g, A.value X g) X where
  app h := A.action X h g
  nat := A.evalNat X g
  nat_mul h j m := by
    have e := congrArg (tensorRight D X.2) (hA.pentagon h j m g X.1)
    simp only [map_mul] at e
    rw [cell_evalNat, cell_evalNat, cell_evalNat, ← mul_assoc, ← mul_assoc]
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_).trans (e.symm.trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_))
    · refine (tensorRight_left ?_ ?_).symm
      · exact (congrArg (fun x => D.tensor (D.tensor x _) _) (A.mul_right h j m)).trans
          ((D.tensor_assoc _ _ _).trans (A.assoc_src h m g X.1).symm)
      · exact (rightArr_rightArr D _ _ _).trans ((rightArr_rightArr D _ _ _).trans
          (congrArg (rightArr D _) (arr_castArr _ _ _).symm))
    · refine ((tensorRight_right ?_ ?_).trans (congrArg _ ?_)).symm
      · exact (congrArg₂ D.tensor (A.mul_right h j m) (A.mul_right m g X.1)).trans
          (A.mul_left h m X.1).symm
      · exact ((A.arr_action X h m).trans (congrArg (rightArr D X.2) (arr_castArr _ _ _))).symm
      · refine (Cells.tensorRight_cross D X.2 _ _).trans ((cross_of_arr_left
          (arr_castArr _ _ _).symm _).trans (cross_of_arr _ ?_))
        exact ((A.arr_action X m g).trans (congrArg (rightArr D X.2) (arr_castArr _ _ _))).symm
    · refine (tensorRight_left ?_ ?_).symm
      · exact (congrArg (fun x => D.tensor _ (D.tensor _ x)) (A.mul_right m g X.1)).trans
          (A.assoc_src h j m X.1).symm
      · change _ = leftArr D (A.obj h j) (leftArr D (A.obj j m) (arr (A.action X m g)))
        rw [A.arr_action, leftArr_rightArr, leftArr_rightArr, mulHom, arr_castArr]
    · refine (tensorRight_right (θ := ((D.right (A.obj g X.1)).map _ _).map (A.assoc h j m g).hom)
        ?_ ?_).trans (congrArg _ (Cells.tensorRight_tensor D (A.obj g X.1) X.2
          (Cells.cell (A.assoc h j m g).hom)).symm)
      · exact (congrArg (D.tensor · _) (A.assoc_tgt h j m g)).trans (A.mul_left h g X.1).symm
      · exact ((A.arr_action X h g).trans (congrArg (rightArr D X.2) (arr_castArr _ _ _))).symm
    · refine tensorRight_left ?_ ?_
      · exact (congrArg (fun x => D.tensor (D.tensor _ x) _) (A.mul_right j m g)).trans
          ((D.tensor_assoc _ _ _).trans (A.assoc_src h j g X.1).symm)
      · change _ = leftArr D (A.obj h j) (arr (A.action (g, A.value X g) j m))
        rw [A.arr_action, leftArr_rightArr, mulHom, arr_castArr, rightArr_rightArr]
    · refine (tensorRight_right (θ := ((D.left (A.obj h j)).map _ _).map (A.assoc j m g X.1).hom)
        ?_ ?_).trans (congrArg _ (Cells.tensorLeft_tensorRight D (A.obj h j) X.2
          (Cells.cell (A.assoc j m g X.1).hom)).symm)
      · exact (congrArg (D.tensor _) (A.assoc_tgt j m g X.1)).trans (A.mul_left h j X.1).symm
      · exact ((A.arr_action X h j).trans (congrArg (rightArr D X.2) (arr_castArr _ _ _))).symm

/-- The commutation of the evaluation with the actions, in words. -/
theorem cell_evaluation_nat (hA : A.IsCoherent) (X : G × D.hom 0 0) (g h j : G) :
    Cells.cell ((evaluation hA X g).nat h j).hom = A.associator X h j g := cell_evalNat X g h j

/-- **The evaluations are natural** in the module. -/
noncomputable def evalSwap (hA : A.IsCoherent) {X Y : G × D.hom 0 0} (p : A.ModuleHom X Y) (g : G) :
    (evaluation hA X g).comp p ≅ (A.freeHom g (p.app g)).comp (evaluation hA Y g) :=
  isoMk (fun h => p.nat h g) fun h j => by
    have e := p.nat_mul h j g
    refine (congrArg (_ * ·) ((A.freeHom g (p.app g)).cell_compNat (evaluation hA Y g) h j)).trans
      (Eq.trans ?_ (congrArg (· * _) ((evaluation hA X g).cell_compNat p h j)).symm)
    rw [cell_evaluation_nat, cell_evaluation_nat, mul_assoc]
    refine Eq.trans (congrArg₂ (· * ·) ?_ (congrArg (· * _) ?_)) e
    · exact DFunLike.congr_fun (left_of_arr (A.arr_action (g, A.value X g) h j)) _
    · exact congrArg (right (A.action Y h g)) (A.cell_freeNat g (p.app g) h j)

end Algebroid

end FurtherProofs.MultifusionClassification
