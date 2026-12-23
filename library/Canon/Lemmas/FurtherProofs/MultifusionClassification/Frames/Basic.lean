/-
Frames of an object of a linear Gray category and algebroids of 1-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair

/-!
# Frames and algebroids

A *frame* of an object `a` of a linear Gray category over an object `i` is a nonzero morphism from
`a` to `i` with a dual and their evaluation.  The products of the duals of some frames with the
frames are endomorphisms of `i`; the evaluations multiply them, associatively up to interchange.
These data are an *algebroid* in the endomorphisms of `i`.

## Main definitions

* `Frame D a i`: frames of `a` over `i`.
* `Algebroid D G`: algebroids on a set `G` in a linear Gray monoid `D`.
* `Algebroid.ofFrames`: the algebroid of a family of frames.
-/

universe w v u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι ι' : Type} {f : ι → ι'}

section

variable (D : LinearGrayCat.{w, u} k ι) {i j l : ι}

/-- The source of an interchange. -/
theorem arr_dom_cross (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    arr (cross D p q).dom = hcomp (rightArr D q.left p) (leftArr D p.right q) :=
  arr_comp_eq _ _

/-- The target of an interchange. -/
theorem arr_cod_cross (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    arr (cross D p q).cod = hcomp (leftArr D p.left q) (rightArr D q.right p) :=
  arr_comp_eq _ _

/-- Tensoring a composite on the left. -/
theorem leftArr_hcomp_of (x : D.hom i j) {p q : Quiver.Total (D.hom j l)} (h : p.right = q.left) :
    leftArr D x (hcomp p q) = hcomp (leftArr D x p) (leftArr D x q) := by
  obtain ⟨a, b, p⟩ := p
  obtain ⟨b', c, q⟩ := q
  cases h
  exact leftArr_hcomp D x p q

/-- Tensoring a composite on the right. -/
theorem rightArr_hcomp_of (y : D.hom j l) {p q : Quiver.Total (D.hom i j)}
    (h : p.right = q.left) :
    rightArr D y (hcomp p q) = hcomp (rightArr D y p) (rightArr D y q) := by
  obtain ⟨a, b, p⟩ := p
  obtain ⟨b', c, q⟩ := q
  cases h
  exact rightArr_hcomp D y p q

end

/-- `e` is the evaluation `y ⊗ x ⟶ 1` of a dual pair. -/
def IsEvaluation (D : LinearGrayCat.{w, u} k ι) {i j : ι} (x : D.hom i j) (y : D.hom j i)
    (e : Quiver.Total (D.hom j j)) : Prop :=
  ∃ (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y), arr ev = e ∧
    Nonempty (eqToHom (D.unit_tensor x).symm ≫ ((D.right x).map _ _).obj coev ≫
        eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev ≫
          eqToHom (D.tensor_unit x) ≅ 𝟙 x) ∧
      Nonempty (eqToHom (D.tensor_unit y).symm ≫ ((D.left y).map _ _).obj coev ≫
        eqToHom (D.tensor_assoc y x y).symm ≫ ((D.right y).map _ _).obj ev ≫
          eqToHom (D.unit_tensor y) ≅ 𝟙 y)

namespace IsEvaluation

variable {D : LinearGrayCat.{w, u} k ι} {i j : ι} {x : D.hom i j} {y : D.hom j i}
  {e : Quiver.Total (D.hom j j)}

/-- The source of an evaluation. -/
theorem left (h : IsEvaluation D x y e) : e.left = D.tensor y x := by
  obtain ⟨ev, -, rfl, -⟩ := h; rfl

/-- The target of an evaluation. -/
theorem right (h : IsEvaluation D x y e) : e.right = D.unit j := by
  obtain ⟨ev, -, rfl, -⟩ := h; rfl

/-- Strict functors preserve evaluations. -/
theorem map {D' : LinearGrayCat.{w, u} k ι'} (Φ : LinearGrayCat.Functor D D' f)
    (h : IsEvaluation D x y e) :
    IsEvaluation D' (Φ.obj i j x) (Φ.obj j i y) (mapArr (Φ.fn j j) e) := by
  obtain ⟨ev, coev, rfl, ⟨a⟩, ⟨b⟩⟩ := h
  refine ⟨castArr (((Φ.fn j j).map _ _).obj ev) (Φ.obj_tensor y x) (Φ.obj_unit j),
    castArr (((Φ.fn i i).map _ _).obj coev) (Φ.obj_unit i) (Φ.obj_tensor x y), arr_castArr _ _ _,
    ⟨castIso (((Φ.fn i j).map _ _).mapIso a) ?_ ?_⟩,
    ⟨castIso (((Φ.fn j i).map _ _).mapIso b) ?_ ?_⟩⟩
  · simp
    rw [mapArr_hcomp _ (D.tensor_assoc x y x), mapArr_rightArr, mapArr_leftArr]
  · exact congrArg arr ((Φ.fn i j).map_id x)
  · simp
    rw [mapArr_hcomp _ (D.tensor_assoc y x y).symm, mapArr_rightArr, mapArr_leftArr]
  · exact congrArg arr ((Φ.fn j i).map_id y)

end IsEvaluation

/-- A *frame* of an object `a` over an object `i`: a nonzero morphism from `a` to `i` with a dual
and their evaluation. -/
def Frame (D : LinearGrayCat.{w, u} k ι) (a i : ι) : Type u :=
  {y : D.hom a i × D.hom i a × Quiver.Total (D.hom a a) //
    IsEvaluation D y.2.1 y.1 y.2.2 ∧ ¬ IsZero (𝟙 y.1)}

namespace Frame

variable {D : LinearGrayCat.{w, u} k ι} {a i : ι} (y : Frame D a i)

/-- The morphism. -/
abbrev obj : D.hom a i := y.1.1

/-- The dual. -/
abbrev dual : D.hom i a := y.1.2.1

/-- The evaluation. -/
abbrev ev : Quiver.Total (D.hom a a) := y.1.2.2

/-- The evaluation belongs to a dual pair. -/
theorem isEvaluation : IsEvaluation D y.dual y.obj y.ev := y.2.1

end Frame

/-- An *algebroid* on the set `G` in a linear Gray monoid: an object for each pair of elements, with
multiplications that are associative up to isomorphism. -/
@[ext]
structure Algebroid (D : LinearGrayCat.{w, u} k (Fin 1)) (G : Type v) where
  /-- The objects. -/
  obj : G → G → D.hom 0 0
  /-- The multiplications. -/
  mul : G → G → G → Quiver.Total (D.hom 0 0)
  /-- The associators. -/
  assoc : G → G → G → G → Cell (D.hom 0 0)
  /-- The sources of the multiplications. -/
  mul_left (g h l : G) : (mul g h l).left = D.tensor (obj g h) (obj h l)
  /-- The targets of the multiplications. -/
  mul_right (g h l : G) : (mul g h l).right = obj g l
  /-- The sources of the associators. -/
  assoc_dom (g h l m : G) : arr (assoc g h l m).dom =
    hcomp (rightArr D (obj l m) (mul g h l)) (mul g l m)
  /-- The targets of the associators. -/
  assoc_cod (g h l m : G) : arr (assoc g h l m).cod =
    hcomp (leftArr D (obj g h) (mul h l m)) (mul g h m)
  /-- The associators are invertible. -/
  isIso_assoc (g h l m : G) : IsIso (assoc g h l m).hom

namespace Algebroid

variable {D D' : LinearGrayCat.{w, u} k (Fin 1)} {G : Type v} {H : Type*}

/-- The image of an algebroid. -/
def map (Φ : LinearGrayCat.Functor D D') (A : Algebroid D G) : Algebroid D' G where
  obj g h := Φ.obj 0 0 (A.obj g h)
  mul g h l := mapArr (Φ.fn 0 0) (A.mul g h l)
  assoc g h l m := mapCell (Φ.fn 0 0) (A.assoc g h l m)
  mul_left g h l := (congrArg (Φ.obj 0 0) (A.mul_left g h l)).trans (Φ.obj_tensor _ _)
  mul_right g h l := congrArg (Φ.obj 0 0) (A.mul_right g h l)
  assoc_dom g h l m := by
    refine (congrArg (mapArr (Φ.fn 0 0)) (A.assoc_dom g h l m)).trans ?_
    rw [mapArr_hcomp, mapArr_rightArr]
    exact (congrArg (D.tensor · _) (A.mul_right g h l)).trans (A.mul_left g l m).symm
  assoc_cod g h l m := by
    refine (congrArg (mapArr (Φ.fn 0 0)) (A.assoc_cod g h l m)).trans ?_
    rw [mapArr_hcomp, mapArr_leftArr]
    exact (congrArg (D.tensor _) (A.mul_right h l m)).trans (A.mul_left g h m).symm
  isIso_assoc g h l m :=
    have := A.isIso_assoc g h l m
    inferInstanceAs (IsIso (((Φ.fn 0 0).map _ _).map (A.assoc g h l m).hom))

/-- The algebroid along a map of sets. -/
def restrict (φ : H → G) (A : Algebroid D G) : Algebroid D H where
  obj g h := A.obj (φ g) (φ h)
  mul g h l := A.mul (φ g) (φ h) (φ l)
  assoc g h l m := A.assoc (φ g) (φ h) (φ l) (φ m)
  mul_left _ _ _ := A.mul_left _ _ _
  mul_right _ _ _ := A.mul_right _ _ _
  assoc_dom _ _ _ _ := A.assoc_dom _ _ _ _
  assoc_cod _ _ _ _ := A.assoc_cod _ _ _ _
  isIso_assoc _ _ _ _ := A.isIso_assoc _ _ _ _

/-- The algebroid of a family of frames: its multiplications are the evaluations, its associators
the interchanges of two evaluations. -/
def ofFrames (D : LinearGrayCat.{w, u} k ι) (i : ι) {a : ι} (y : G → Frame D a i) :
    Algebroid (D.reindex fun _ => i) G where
  obj g h := D.tensor (y g).dual (y h).obj
  mul g h l := leftArr D (y g).dual (rightArr D (y l).obj (y h).ev)
  assoc g h l m := leftCell D (y g).dual (rightCell D (y m).obj (cross D (y h).ev (y l).ev))
  mul_left g h l := by
    change D.tensor _ (D.tensor (y h).ev.left _) = D.tensor (D.tensor _ _) (D.tensor _ _)
    rw [(y h).isEvaluation.left, D.tensor_assoc, D.tensor_assoc]
  mul_right g h l := by
    change D.tensor _ (D.tensor (y h).ev.right _) = D.tensor _ _
    rw [(y h).isEvaluation.right, D.unit_tensor]
  assoc_dom g h l m := by
    change arr (leftCell D _ (rightCell D _ (cross D _ _))).dom =
      hcomp (rightArr D (D.tensor _ _) _) _
    rw [arr_dom_leftCell, arr_dom_rightCell, arr_dom_cross, rightArr_hcomp_of, leftArr_hcomp_of,
      (y h).isEvaluation.right, (y l).isEvaluation.left, leftArr_unit, rightArr_rightArr,
      ← leftArr_rightArr, rightArr_rightArr, D.tensor_assoc]
    all_goals rfl
  assoc_cod g h l m := by
    change arr (leftCell D _ (rightCell D _ (cross D _ _))).cod =
      hcomp (leftArr D (D.tensor _ _) _) _
    rw [arr_cod_leftCell, arr_cod_rightCell, arr_cod_cross, rightArr_hcomp_of, leftArr_hcomp_of,
      (y h).isEvaluation.left, (y l).isEvaluation.right, rightArr_unit,
      leftArr_rightArr D (y h).dual, leftArr_rightArr, leftArr_rightArr, leftArr_rightArr,
      leftArr_leftArr, leftArr_leftArr, D.tensor_assoc]
    all_goals rfl
  isIso_assoc g h l m := by
    have : IsIso (cross D (y h).ev (y l).ev).hom :=
      inferInstanceAs (IsIso (D.interchange (y h).ev.hom (y l).ev.hom).hom)
    exact inferInstanceAs (IsIso (((D.left (y g).dual).map _ _).map
      (((D.right (y m).obj).map _ _).map (cross D (y h).ev (y l).ev).hom)))

end Algebroid

end FurtherProofs.MultifusionClassification
