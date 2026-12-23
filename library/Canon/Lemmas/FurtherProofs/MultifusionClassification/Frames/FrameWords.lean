/-
The algebroid of some frames, in words of 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FreeModules
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords

/-!
# The algebroid of some frames in words

Let `B` be the image of the algebroid of some frames under a strict functor `θ`.  Its
multiplications, actions on free left modules and associators are images of evaluations and of their
interchanges, under the strict 2-functors that multiply with the duals of the frames and apply `θ`.

## Main definitions

* `frameFun θ y g`: the product with the dual of the frame `y g`, followed by `θ`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid ModuleHom
open Cells (tensorLeft tensorRight mapFun)

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o i : ι}

namespace Frame

variable (z : Frame W i o) {j : ι}

/-- Products with the source of an evaluation. -/
theorem leftArr_ev_left (q : Quiver.Total (W.hom i j)) :
    leftArr W z.ev.left q = leftArr W z.obj (leftArr W z.dual q) :=
  (congrArg (leftArr W · q) z.isEvaluation.left).trans (leftArr_leftArr W _ _ q).symm

/-- Products with the target of an evaluation. -/
theorem leftArr_ev_right (q : Quiver.Total (W.hom i j)) : leftArr W z.ev.right q = q :=
  (congrArg (leftArr W · q) z.isEvaluation.right).trans (leftArr_unit W q)

/-- Products with the source of an evaluation, in words. -/
theorem tensorLeft_ev_left (x : Cells (W.hom i j)) :
    tensorLeft W z.ev.left x = tensorLeft W z.obj (tensorLeft W z.dual x) :=
  (congrArg (tensorLeft W · x) z.isEvaluation.left).trans (Cells.tensorLeft_tensor W _ _ x)

/-- Products with the target of an evaluation, in words. -/
theorem tensorLeft_ev_right (x : Cells (W.hom i j)) : tensorLeft W z.ev.right x = x :=
  (congrArg (tensorLeft W · x) z.isEvaluation.right).trans (Cells.tensorLeft_unit W x)

end Frame

variable {D : LinearGrayCat.{w, u} k (Fin 1)} (θ : (W.reindex fun _ => o) ⟶ D) {G : Type u}
  (y : G → Frame W i o) {B : Algebroid D G}

/-- The image of the product with the dual of a frame. -/
def frameFun (g : G) :
    LinearTwoFun (W.hom i o) (D.hom 0 0) fun x => θ.obj 0 0 (W.tensor (y g).dual x) :=
  (W.left (y g).dual).comp (θ.fn 0 0)

/-- The image of the product with the dual of a frame, on 1-morphisms. -/
theorem mapArr_frameFun (g : G) (q : Quiver.Total (W.hom i o)) :
    mapArr (frameFun θ y g) q = mapArr (θ.fn 0 0) (leftArr W (y g).dual q) := rfl

/-- The image of the product with the dual of a frame, in words. -/
theorem mapFun_frameFun (g : G) (x : Cells (W.hom i o)) :
    mapFun (frameFun θ y g) x = mapFun (θ.fn 0 0) (tensorLeft W (y g).dual x) :=
  DFunLike.congr_fun (f := mapFun (frameFun θ y g))
    (g := (mapFun (θ.fn 0 0)).comp (tensorLeft W (y g).dual)) (Cells.hom_ext fun _ => rfl) x

variable {θ y} (hB : B = (ofFrames W o y).map θ)

include hB

/-- The multiplications. -/
theorem arr_mulHom_frames (g h l : G) :
    arr (B.mulHom g h l) = mapArr (frameFun θ y g) (rightArr W (y l).obj (y h).ev) := by
  subst hB
  exact arr_castArr _ _ _

/-- The values of free left modules. -/
theorem value_frames (l : G) (r : W.hom o o) (g : G) : B.value (l, θ.obj 0 0 r) g =
    θ.obj 0 0 (W.tensor (y g).dual (W.tensor (y l).obj r)) := by
  subst hB
  exact (θ.obj_tensor (i := 0) (j := 0) (l := 0) (W.tensor (y g).dual (y l).obj) r).symm.trans
    (congrArg (θ.obj 0 0) (W.tensor_assoc _ _ _))

/-- The actions on free left modules. -/
theorem arr_action_frames (l : G) (r : W.hom o o) (g h : G) :
    arr (B.action (l, θ.obj 0 0 r) g h) =
      mapArr (frameFun θ y g) (rightArr W (W.tensor (y l).obj r) (y h).ev) := by
  refine (B.arr_action (l, θ.obj 0 0 r) g h).trans ((congrArg (rightArr D (θ.obj 0 0 r))
    (arr_mulHom_frames hB g h l)).trans ((mapArr_rightArr θ (i := 0) (j := 0) (l := 0) r
      (leftArr W (y g).dual (rightArr W (y l).obj (y h).ev))).symm.trans
        ((congrArg (mapArr (θ.fn 0 0)) ?_).trans (mapArr_frameFun θ y g _).symm)))
  exact (leftArr_rightArr W _ _ _).symm.trans (congrArg (leftArr W _) (rightArr_rightArr W _ _ _))

/-- The associators of free left modules. -/
theorem associator_frames (l : G) (r : W.hom o o) (g h m : G) :
    B.associator (l, θ.obj 0 0 r) g h m = mapFun (frameFun θ y g)
      (Cells.cross W (y h).ev.hom (rightArr W (W.tensor (y l).obj r) (y m).ev).hom) := by
  subst hB
  refine (Cells.mapFun_tensorRight θ (i := 0) (j := 0) (l := 0) r (tensorLeft W (y g).dual
    (tensorRight W (y l).obj (Cells.cross W (y h).ev.hom (y m).ev.hom)))).symm.trans
      ((congrArg (mapFun (θ.fn 0 0)) ?_).trans (mapFun_frameFun θ y g _).symm)
  refine (Cells.tensorLeft_tensorRight W _ _ _).symm.trans (congrArg (tensorLeft W _) ?_)
  exact (Cells.tensorRight_tensor W _ _ _).symm.trans (Cells.tensorRight_cross W _ _ _)

/-- Products with the objects of the algebroid. -/
theorem leftArr_frames (g h : G) (q : Quiver.Total (W.hom i o)) :
    leftArr D (B.obj g h) (mapArr (frameFun θ y h) q) =
      mapArr (frameFun θ y g) (leftArr W (y h).obj (leftArr W (y h).dual q)) := by
  subst hB
  refine (mapArr_leftArr θ (i := 0) (j := 0) (l := 0) (W.tensor (y g).dual (y h).obj)
    (leftArr W (y h).dual q)).symm.trans ((congrArg (mapArr (θ.fn 0 0)) ?_).trans
      (mapArr_frameFun θ y g _).symm)
  exact (leftArr_leftArr W _ _ _).symm

/-- Products with the objects of the algebroid, in words. -/
theorem tensorLeft_frames (g h : G) (x : Cells (W.hom i o)) :
    tensorLeft D (B.obj g h) (mapFun (frameFun θ y h) x) =
      mapFun (frameFun θ y g) (tensorLeft W (y h).obj (tensorLeft W (y h).dual x)) := by
  subst hB
  rw [mapFun_frameFun, mapFun_frameFun]
  refine (Cells.mapFun_tensorLeft θ (i := 0) (j := 0) (l := 0) (W.tensor (y g).dual (y h).obj)
    (tensorLeft W (y h).dual x)).symm.trans (congrArg (mapFun (θ.fn 0 0)) ?_)
  exact Cells.tensorLeft_tensor W _ _ _

/-- Interchanges with the multiplications. -/
theorem cross_frames (g h l : G) {a b : D.hom 0 0} {p : a ⟶ b} {q : Quiver.Total (W.hom i o)}
    (hp : arr p = mapArr (frameFun θ y l) q) : Cells.cross D (B.mulHom g h l) p =
      mapFun (frameFun θ y g)
        (Cells.cross W (y h).ev.hom (leftArr W (y l).obj (leftArr W (y l).dual q)).hom) := by
  rw [cross_of_arr_left (arr_mulHom_frames hB g h l), cross_of_arr _ hp, mapFun_frameFun]
  refine (Cells.mapFun_cross θ (i := 0) (j := 0) (l := 0) (leftArr W (y g).dual
    (rightArr W (y l).obj (y h).ev)).hom (leftArr W (y l).dual q).hom).symm.trans
      (congrArg (mapFun (θ.fn 0 0)) ?_)
  exact (Cells.tensorLeft_cross W _ _ _).symm.trans (congrArg _ (Cells.cross_middle W _ _ _))

end FurtherProofs.MultifusionClassification
