/-
Representations of algebroids that are related to all others.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Representations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Gray

/-!
# Models of the representations of algebroids

A model of the representations of some algebroids is a representation together with relations
between the linear Gray categories of all representations and its own.

## Main definitions

* `Frame.eval`: the evaluation of a frame, as a 1-morphism.
* `RepresentationModel m`: models of the representations of `m`.
-/

universe w u

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

namespace Frame

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {a i : ι}
  (y : Frame D a i)

/-- The evaluation of a frame, as a 1-morphism. -/
def eval : D.tensor y.obj y.dual ⟶ D.unit a :=
  castArr y.ev.hom y.isEvaluation.left y.isEvaluation.right

theorem arr_eval : arr y.eval = y.ev := arr_castArr _ _ _

end Frame

variable {k : Type u} [Field k] {n : ℕ} {z : BimoduleContext k 0}
  {m : Fin n → RealizedAlgebroid z}

/-- The strict 2-functor of the map of the corner of a representation. -/
abbrev Representation.cornerFun (W : Representation m) :
    LinearTwoFun ((gray W.context).hom 0 0) ((gray z).hom 0 0) (W.corner.1.functor.obj 0 0) :=
  W.corner.1.functor.fn 0 0

variable (m) in
/-- A *model* of the representations of `m`: a representation with natural relations to all others,
in which the frames belong together and the corners have equal images in `z`. -/
structure RepresentationModel where
  /-- The representation. -/
  base : Representation m
  /-- The relations between the linear Gray categories. -/
  rel (W : Representation m) : GrayRelation (gray W.context) (gray base.context)
  /-- Morphisms of representations carry pairs of objects to pairs. -/
  map_obj {V W : Representation m} (f : V ⟶ W) {i j : Fin (n + 1)} (a : (rel V).P.Obj i j) :
    (rel W).obj (f.hom.1.functor.obj i j a.fst) a.snd
  /-- Morphisms of representations carry pairs of 1-morphisms to pairs. -/
  map_one {V W : Representation m} (f : V ⟶ W) {i j : Fin (n + 1)} {a b : (rel V).P.Obj i j}
    (p : PairPredicates.Hom a b) :
    (rel W).one (((f.hom.1.functor.fn i j).map _ _).obj p.fst) p.snd
  /-- Morphisms of representations carry pairs of 2-morphisms to pairs. -/
  map_two {V W : Representation m} (f : V ⟶ W) {i j : Fin (n + 1)} {a b : (rel V).P.Obj i j}
    {p q : PairPredicates.Hom a b} {θ : p.fst ⟶ q.fst} {κ : p.snd ⟶ q.snd}
    (h : (rel V).two θ κ) : (rel W).two (((f.hom.1.functor.fn i j).map _ _).map θ) κ
  /-- All 1-morphisms between first members of pairs belong to pairs. -/
  exists_one (W : Representation m) {i j : Fin (n + 1)} {a b : (rel W).P.Obj i j}
    (p : a.fst ⟶ b.fst) : ∃ q : a.snd ⟶ b.snd, (rel W).one p q
  /-- First members of pairs have first members of pairs as duals. -/
  exists_dual (W : Representation m) {i j : Fin (n + 1)} (a : (rel W).P.Obj i j) :
    (∃ b : (rel W).P.Obj j i, (gray W.context).IsDualPair a.fst b.fst) ∧
      ∃ b : (rel W).P.Obj j i, (gray W.context).IsDualPair b.fst a.fst
  /-- The frames belong together. -/
  obj_frame (W : Representation m) (j : Fin n) (g : (m j).index) :
    (rel W).obj (W.frame j g).obj (base.frame j g).obj
  /-- The duals of the frames belong together. -/
  obj_dual (W : Representation m) (j : Fin n) (g : (m j).index) :
    (rel W).obj (W.frame j g).dual (base.frame j g).dual
  /-- The evaluations of the frames belong together. -/
  one_eval (W : Representation m) (j : Fin n) (g : (m j).index) :
    (rel W).one (W.frame j g).eval (base.frame j g).eval
  /-- Pairs of 2-morphisms over the object `0` have equal images in `z`. -/
  corner_eq (W : Representation m) {a b : (rel W).P.Obj 0 0} {p q : PairPredicates.Hom a b}
    {θ : p.fst ⟶ q.fst} {κ : p.snd ⟶ q.snd} (h : (rel W).two θ κ) :
    GrayCategories.cell ((W.cornerFun.map _ _).map θ) =
      GrayCategories.cell ((base.cornerFun.map _ _).map κ)

end FurtherProofs.MultifusionClassification
