/-
Homomorphisms of free left modules with the values of 1-morphisms between multiples of frames.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FrameWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Names

/-!
# Columns of 1-morphisms

Homomorphisms of free left modules with the values of 1-morphisms of a linear Gray category with
frames are closed under composition and products, and contain the evaluations and the free left
modules of 1-morphisms.

## Main results

* `isColumn_id`, `IsColumn.comp`: identities and composites.
* `IsColumn.act`, `IsColumn.map`: products with objects on the right and on the left.
* `isColumn_freeHom_of_arr`, `isColumn_evaluation`: free left modules and evaluations.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid ModuleHom
open Cells (left right tensorLeft tensorRight mapFun)

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D} {G : ι → Type u}
  {y : ∀ i, G i → Frame W i o} {i j : ι}

section

variable {B : Algebroid D (G i)}

/-- The interchanges of the multiplications with images of 1-morphisms. -/
theorem cross_mulHom_frames (hy : B = (ofFrames W o (y i)).map θ) (g h l : G i)
    {u : Quiver.Total (W.hom o o)} {a b : D.hom 0 0} {v : a ⟶ b}
    (hv : arr v = mapArr (θ.fn 0 0) u) : Cells.cross D (B.mulHom g h l) v =
      mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual
        (Cells.cross W (y i h).ev.hom (leftArr W (y i l).obj u).hom)) := by
  refine (cross_of_arr_left (arr_mulHom_frames hy g h l) v).trans ((cross_of_arr _ hv).trans
    ((Cells.mapFun_cross θ _ _).symm.trans (congrArg (mapFun (θ.fn 0 0)) ?_)))
  exact (Cells.tensorLeft_cross W (y i g).dual _ _).symm.trans
    (congrArg _ (Cells.cross_middle W (y i l).obj (y i h).ev.hom u.hom))

/-- The identities are columns. -/
theorem isColumn_id (hy : B = (ofFrames W o (y i)).map θ) (l : G i) (r : W.hom o o) :
    IsColumn θ y (idArr (W.tensor (y i l).obj r)) (ModuleHom.id (A := B) (l, θ.obj 0 0 r)) where
  arr_app g := by
    rw [leftArr_id]
    exact (congrArg idArr (value_frames hy l r g)).trans (mapArr_id (θ.fn 0 0) _).symm
  cell_nat g h := by
    exact (cell_id_nat g h).trans ((map_one (mapFun (frameFun θ (y i) g))).symm.trans
      (congrArg (mapFun (frameFun θ (y i) g))
        (Cells.cross_id_right W (y i h).ev.hom (W.tensor (y i l).obj r)).symm))

/-- The free left modules of the image of a 1-morphism have the values of its product with a
frame. -/
theorem isColumn_freeHom_of_arr (hy : B = (ofFrames W o (y i)).map θ) (l : G i)
    {u : Quiver.Total (W.hom o o)} {a b : D.hom 0 0} {v : a ⟶ b}
    (hv : arr v = mapArr (θ.fn 0 0) u) :
    IsColumn θ y (leftArr W (y i l).obj u) (B.freeHom l v) where
  arr_app g := by
    have e : B.obj g l = θ.obj 0 0 (W.tensor (y i g).dual (y i l).obj) := congrArg (obj · g l) hy
    rw [leftArr_leftArr]
    exact (congrArg₂ (leftArr D) e hv).trans (mapArr_leftArr θ _ u).symm
  cell_nat g h := (B.cell_freeNat l _ g h).trans (cross_mulHom_frames hy g h l hv)

/-- Composites of columns are columns. -/
theorem IsColumn.comp (hy : B = (ofFrames W o (y i)).map θ) {X Y Z : G i × D.hom 0 0}
    {x x' x'' : W.hom i o} {q : x ⟶ x'} {q' : x' ⟶ x''} {p : B.ModuleHom X Y} {p' : B.ModuleHom Y Z}
    (h : IsColumn θ y (arr q) p) (h' : IsColumn θ y (arr q') p') :
    IsColumn θ y (arr (q ≫ q')) (p.comp p') where
  arr_app g := by
    refine (arr_comp_eq _ _).trans ((congrArg₂ hcomp (h.arr_app g) (h'.arr_app g)).trans ?_)
    refine (mapArr_hcomp (θ.fn 0 0) rfl).symm.trans (congrArg _ ?_)
    exact (arr_comp_eq _ _).symm.trans (congrArg arr ((W.left (y i g).dual).map_comp q q').symm)
  cell_nat g m := by
    refine (p.cell_compNat p' g m).trans (Eq.trans ?_ (congrArg (mapFun (frameFun θ (y i) g))
      (Cells.cross_comp_right W (y i m).ev.hom q q')).symm)
    rw [map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (DFunLike.congr_fun (right_of_arr ?_) _).trans ((congrArg _ (h.cell_nat g m)).trans
        (Cells.mapFun_right (frameFun θ (y i) g) _ _).symm)
      exact (h'.arr_app g).trans (congrArg (mapArr (frameFun θ (y i) g))
        ((y i m).leftArr_ev_right (arr q')).symm)
    · refine (DFunLike.congr_fun (left_of_arr ?_) _).trans ((congrArg _ (h'.cell_nat g m)).trans
        (Cells.mapFun_left (frameFun θ (y i) g) _ _).symm)
      exact (congrArg (leftArr D _) (h.arr_app m)).trans ((leftArr_frames hy g m (arr q)).trans
        (congrArg (mapArr (frameFun θ (y i) g)) ((y i m).leftArr_ev_left (arr q)).symm))

/-- Products of columns with objects on the right are columns. -/
theorem IsColumn.act {X Y : G i × D.hom 0 0} {q : Quiver.Total (W.hom i o)} {p : B.ModuleHom X Y}
    (h : IsColumn θ y q p) (r : W.hom o o) :
    IsColumn θ y (rightArr W r q) (ModuleHom.act (θ.obj 0 0 r) p) where
  arr_app g := by
    rw [leftArr_rightArr]
    exact (arr_actApp _ p g).trans ((congrArg (rightArr D _) (h.arr_app g)).trans
      (mapArr_rightArr θ r (leftArr W (y i g).dual q)).symm)
  cell_nat g m := by
    refine (cell_actNat _ p g m).trans ((congrArg (tensorRight D _) (h.cell_nat g m)).trans
      ((Cells.mapFun_tensorRight θ r _).symm.trans (congrArg (mapFun (θ.fn 0 0)) ?_)))
    exact (Cells.tensorLeft_tensorRight W _ r _).symm.trans
      (congrArg (tensorLeft W (y i g).dual) (Cells.tensorRight_cross W r (y i m).ev.hom q.hom))

end

variable {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent}

/-- Objects and strict 2-functors with a common name send columns to columns. -/
theorem IsColumn.map (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {x : W.hom i j}
    {U : (moduleFamily hA).Fun i j} (hx : IsNamed θ y hA x U) {X Y : (moduleFamily hA).hom j}
    {q : Quiver.Total (W.hom j o)} {p : X ⟶ Y} (h : IsColumn θ y q p) :
    IsColumn θ y (leftArr W x q) ((U.fn.map X Y).obj p) := by
  cases hx with
  | one =>
    rw [leftArr_unit]
    exact h
  | word g r m =>
    rw [← leftArr_leftArr, ← leftArr_leftArr]
    exact isColumn_freeHom_of_arr (hy i) g ((congrArg (leftArr D _) (h.arr_app m)).trans
      (mapArr_leftArr θ r (leftArr W (y j m).dual q)).symm)

/-- The evaluations of free left modules are columns of the evaluations. -/
theorem isColumn_evaluation_tensor (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) (l m : G i)
    (r : W.hom o o) : IsColumn θ y (rightArr W (W.tensor (y i l).obj r) (y i m).ev)
      (evaluation (hA i) (l, θ.obj 0 0 r) m) where
  arr_app g := arr_action_frames (hy i) l r g m
  cell_nat g h := (cell_evaluation_nat (hA i) (l, θ.obj 0 0 r) m g h).trans
    ((associator_frames (hy i) l r g h m).trans (mapFun_frameFun θ (y i) g _))

/-- The evaluations of free left modules on the unit are columns of the evaluations. -/
theorem isColumn_evaluation (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) (l m : G i) :
    IsColumn θ y (rightArr W (y i l).obj (y i m).ev) (evaluation (hA i) (l, D.unit 0) m) := by
  have h := isColumn_evaluation_tensor (hA := hA) hy l m (W.unit o)
  have e : θ.obj 0 0 (W.unit o) = D.unit 0 := θ.obj_unit 0
  rw [W.tensor_unit, e] at h
  exact h

end FurtherProofs.MultifusionClassification
