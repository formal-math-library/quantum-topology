/-
The algebroid of the free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Trivial
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitValues
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordEvaluations

/-!
# The algebroid of free left modules

The free left modules at the elements of an algebroid are words from a trivial algebroid.  With
their values as duals and the actions as evaluations they form an algebroid again.  Its values at
the unit are the algebroid one began with.

## Main result

* `Algebroid.eq_map_ofFrames`: the algebroid of the free left modules.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (tensorLeft tensorRight mapFun)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- Algebroids are equal if their objects, multiplications and associators are, the associators up
to the names of their ends. -/
theorem ext_of_cell {G : Type*} {A B : Algebroid D G} (h : ∀ g l, A.obj g l = B.obj g l)
    (h' : ∀ g l m, A.mul g l m = B.mul g l m)
    (h'' : ∀ g l m n, Cells.cell (A.assoc g l m n).hom = Cells.cell (B.assoc g l m n).hom) :
    A = B := by
  refine Algebroid.ext (funext₂ h) (funext₂ fun g l => funext (h' g l))
    (funext₂ fun g l => funext₂ fun m n => ?_)
  have h1 : arr (A.assoc g l m n).dom = arr (B.assoc g l m n).dom := by
    rw [A.assoc_dom, B.assoc_dom, h, h', h']
  have h2 : arr (A.assoc g l m n).cod = arr (B.assoc g l m n).cod := by
    rw [A.assoc_cod, B.assoc_cod, h, h', h']
  exact cell_eq_of_heq h1 h2 (heq_of_arr_of_cell h1 h2 (h'' g l m n))

variable {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
  (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit) {o : ι} {e : G o} (he : (A o).IsTrivial e)

/-- **The algebroid of the free left modules**: its values at the unit are the algebroid. -/
theorem eq_map_ofFrames {j : ι} (y : G j → Frame (wordGray hA hG hs) j o)
    (h1 : ∀ g, (y g).obj = ⟨word hA g (D.unit 0) e, .word g _ e⟩)
    (h2 : ∀ g, (y g).dual = ⟨word hA e (D.unit 0) g, .word e _ g⟩) {r : D.hom 0 0}
    (hr : r = D.unit 0) (h3 : ∀ g, (y g).ev = arr (B := (wordGray hA hG hs).hom j j)
      (a := ⟨word hA g r g, .word g r g⟩) (b := (wordGray hA hG hs).unit j) (evalTrans hA g hr)) :
    A j = (ofFrames (wordGray hA hG hs) o y).map
      ((unitValueFunctor hA hG hs he).comp (ofCorner D)) := by
  have e₁ : D.tensor (D.unit 0) ((A o).value (e, D.unit 0) e) = D.unit 0 := by
    rw [he.value_eq, D.unit_tensor]
  let Z (l : G j) : modules (hA j) := (l, D.tensor (D.unit 0) ((A o).value (e, D.unit 0) e))
  refine ext_of_cell (fun g h => ?_) (fun g h l => ?_) fun g h l m => ?_
  · change _ = unitValue hA hG hs e ((wordGray hA hG hs).tensor (y g).dual (y h).obj)
    rw [h1, h2]
    refine ((he.value_eq _ e).trans ((D.unit_tensor _).trans ?_)).symm
    exact (congrArg (D.tensor _) e₁).trans (D.tensor_unit _)
  · change _ = mapArr (unitValueFun hA hG hs e) (leftArr (wordGray hA hG hs) (y g).dual
      (rightArr (wordGray hA hG hs) (y l).obj (y h).ev))
    rw [h1, h2, h3]
    refine ((congrArg (leftArr D · _) he.obj).trans ((leftArr_unit D _).trans ((leftArr_unit D
      (arr (ModuleHom.app (evalApp (hA j) h hr (Z l)) g))).trans ?_))).symm
    refine (arr_app_evalApp (hA j) h hr _ g).trans (((A j).arr_action _ g h).trans ?_)
    exact (congrArg (rightArr D · _) e₁).trans ((rightArr_unit D _).trans (arr_castArr _ _ _))
  · change _ = Cells.cell (mapCell (unitValueFun hA hG hs e) (leftCell (wordGray hA hG hs)
      (y g).dual (rightCell (wordGray hA hG hs) (y m).obj
        (cross (wordGray hA hG hs) (y h).ev (y l).ev)))).hom
    rw [h1, h2, h3, h3]
    refine ((congrArg (tensorLeft D · _) he.obj).trans ((Cells.tensorLeft_unit D _).trans
      ((Cells.tensorLeft_unit D (Cells.cell (component (evalAppNat (hA j) h hr
        (evalApp (hA j) l hr (Z m))).hom g))).trans ?_))).symm
    refine (mapFun_evalAppNat (hA j) h hr (evalApp (hA j) l hr (Z m)) g).trans ?_
    refine (congrArg (fun p : Quiver.Total (modules (hA j)) => Cells.cell (ModuleHom.nat p.hom g
      h).hom) (arr_evalApp (hA j) l hr (Z m))).trans ((cell_evaluation_nat (hA j) (Z m) l g
        h).trans ?_)
    exact (congrArg (tensorRight D · _) e₁).trans (Cells.tensorRight_unit D _)

end Algebroid

end FurtherProofs.MultifusionClassification
