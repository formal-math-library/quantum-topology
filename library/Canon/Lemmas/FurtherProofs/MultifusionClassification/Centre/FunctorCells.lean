/-
Strict functors of linear Gray categories on cells without their ends.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Cells

/-!
# Strict functors on cells

A strict functor of linear Gray categories commutes with tensoring by objects and with interchange,
as functions on 1-morphisms and 2-morphisms with their ends.
-/

universe w u

open CategoryTheory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)

/-- A preimage of a 2-morphism, with its ends. -/
@[simp]
theorem mapCell_preimage {a b : B} [(F.map a b).Full] {p q : a ⟶ b}
    (θ : (F.map a b).obj p ⟶ (F.map a b).obj q) :
    mapCell F (cell ((F.map a b).preimage θ)) = cell θ :=
  congrArg cell ((F.map a b).map_preimage θ)

/-- A strict 2-functor preserves identities. -/
@[simp]
theorem mapArr_id (x : B) : mapArr F (idArr x) = idArr (f x) :=
  congrArg arr (F.map_id x)

/-- A strict 2-functor preserves composites of 1-morphisms. -/
theorem mapArr_hcomp {p q : Quiver.Total B} (h : p.right = q.left) :
    mapArr F (hcomp p q) = hcomp (mapArr F p) (mapArr F q) := by
  obtain ⟨a, b, p⟩ := p
  obtain ⟨b', c, q⟩ := q
  cases h
  rw [← arr_comp_eq]
  exact (congrArg arr (F.map_comp p q)).trans (arr_comp_eq _ _)

end

variable {ι ι' : Type} {D : LinearGrayCat.{w, u} k ι} {D' : LinearGrayCat.{w, u} k ι'} {f : ι → ι'}
  (Φ : LinearGrayCat.Functor D D' f) {i j l : ι}

/-- A strict functor commutes with tensoring 1-morphisms on the left. -/
@[simp]
theorem mapArr_leftArr (x : D.hom i j) (p : Quiver.Total (D.hom j l)) :
    mapArr (Φ.fn i l) (leftArr D x p) = leftArr D' (Φ.obj i j x) (mapArr (Φ.fn j l) p) :=
  arr_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left x _ _) p.hom

/-- A strict functor commutes with tensoring 1-morphisms on the right. -/
@[simp]
theorem mapArr_rightArr (y : D.hom j l) (p : Quiver.Total (D.hom i j)) :
    mapArr (Φ.fn i l) (rightArr D y p) = rightArr D' (Φ.obj j l y) (mapArr (Φ.fn i j) p) :=
  arr_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right y _ _) p.hom

/-- A strict functor commutes with tensoring 2-morphisms on the left. -/
@[simp]
theorem mapCell_leftCell (x : D.hom i j) (θ : Cell (D.hom j l)) :
    mapCell (Φ.fn i l) (leftCell D x θ) = leftCell D' (Φ.obj i j x) (mapCell (Φ.fn j l) θ) :=
  cell_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_left x _ _) θ.hom

/-- A strict functor commutes with tensoring 2-morphisms on the right. -/
@[simp]
theorem mapCell_rightCell (y : D.hom j l) (θ : Cell (D.hom i j)) :
    mapCell (Φ.fn i l) (rightCell D y θ) = rightCell D' (Φ.obj j l y) (mapCell (Φ.fn i j) θ) :=
  cell_of_heq (Φ.obj_tensor _ _) (Φ.obj_tensor _ _) (Φ.fn_right y _ _) θ.hom

/-- A strict functor preserves interchanges. -/
@[simp]
theorem mapCell_cross (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    mapCell (Φ.fn i l) (cross D p q) = cross D' (mapArr (Φ.fn i j) p) (mapArr (Φ.fn j l) q) := by
  refine cell_eq_of_heq ?_ ?_ (Φ.fn_interchange p.hom q.hom)
  · refine (congrArg arr ((Φ.fn i l).map_comp _ _)).trans (arr_comp ?_ ?_)
    · exact mapArr_rightArr Φ q.left p
    · exact mapArr_leftArr Φ p.right q
  · refine (congrArg arr ((Φ.fn i l).map_comp _ _)).trans (arr_comp ?_ ?_)
    · exact mapArr_leftArr Φ p.left q
    · exact mapArr_rightArr Φ q.right p

/-- A strict functor preserves inverse interchanges. -/
@[simp]
theorem mapCell_crossInv (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    mapCell (Φ.fn i l) (crossInv D p q) =
      crossInv D' (mapArr (Φ.fn i j) p) (mapArr (Φ.fn j l) q) :=
  cell_inv (e := ((Φ.fn i l).map _ _).mapIso (D.interchange p.hom q.hom)) (mapCell_cross Φ p q)

/-- The induced functor on endomorphisms of units, on 1-morphisms with their ends. -/
@[simp]
theorem arr_endMap (z : D.EndUnit i) : arr ((Φ.endMap i).obj z) = mapArr (Φ.fn i i) (arr z) :=
  arr_castEnd _ _

/-- The induced functor on endomorphisms of units, on 2-morphisms with their ends. -/
@[simp]
theorem cell_endMap {z z' : D.EndUnit i} (θ : z ⟶ z') :
    cell ((Φ.endMap i).map θ) = mapCell (Φ.fn i i) (cell θ) :=
  cell_castEnd _ _

end FurtherProofs.MultifusionClassification
