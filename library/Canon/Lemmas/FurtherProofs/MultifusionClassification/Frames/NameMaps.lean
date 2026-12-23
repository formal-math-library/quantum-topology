/-
Strict functors that preserve frames preserve names.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Names
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords

/-!
# Images of objects with frames

A strict functor of linear Gray categories that preserves the frames and their algebroids preserves
the names of objects, and the pairs of morphisms and transformations with the same values.

## Main definitions

* `PreservesFrames Φ θ θ' y y'`: the functor `Φ` preserves frames and their algebroids.

## Main results

* `IsNamed.map`, `IsImage.map`, `IsImageTwo.map`: the images of related pairs are related.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (tensorLeft tensorRight mapFun)

variable {k : Type w} [Field k] {ι : Type} {W W' : LinearGrayCat.{w, u} k ι} {o i j : ι}

/-- Strict functors preserve products with two objects. -/
theorem mapArr_leftArr_rightArr (Φ : W ⟶ W') {i' j' : ι} (a : W.hom i' i) (b : W.hom j j')
    (p : Quiver.Total (W.hom i j)) : mapArr (Φ.fn i' j') (leftArr W a (rightArr W b p)) =
      leftArr W' (Φ.obj i' i a) (rightArr W' (Φ.obj j j' b) (mapArr (Φ.fn i j) p)) :=
  (mapArr_leftArr Φ a _).trans (congrArg (leftArr W' _) (mapArr_rightArr Φ b p))

/-- Strict functors preserve products of interchanges with an object. -/
theorem mapFun_tensorLeft_cross (Φ : W ⟶ W') {i' j' : ι} (a : W.hom i' i)
    (p : Quiver.Total (W.hom i j)) (q : Quiver.Total (W.hom j j')) :
    mapFun (Φ.fn i' j') (tensorLeft W a (Cells.cross W p.hom q.hom)) =
      tensorLeft W' (Φ.obj i' i a)
        (Cells.cross W' (mapArr (Φ.fn i j) p).hom (mapArr (Φ.fn j j') q).hom) :=
  (Cells.mapFun_tensorLeft Φ a _).trans (congrArg (tensorLeft W' _) (Cells.mapFun_cross Φ _ _))

variable {D : LinearGrayCat.{w, u} k (Fin 1)} {G : ι → Type u}

/-- The strict functor `Φ` preserves frames over `o` and the images of endomorphisms of `o`. -/
structure PreservesFrames (Φ : W ⟶ W') (θ : (W.reindex fun _ => o) ⟶ D)
    (θ' : (W'.reindex fun _ => o) ⟶ D) (y : ∀ i, G i → Frame W i o)
    (y' : ∀ i, G i → Frame W' i o) : Prop where
  /-- It preserves the images of endomorphisms of `o`. -/
  map_corner : (LinearGrayCat.reindexFunctor fun _ => o).map Φ ≫ θ' = θ
  /-- It preserves the frames. -/
  map_frame (i : ι) (g : G i) : (Φ.obj i o (y i g).obj, Φ.obj o i (y i g).dual,
    mapArr (Φ.fn i i) (y i g).ev) = (y' i g).1

variable {Φ : W ⟶ W'} {θ : (W.reindex fun _ => o) ⟶ D} {θ' : (W'.reindex fun _ => o) ⟶ D}
  {y : ∀ i, G i → Frame W i o} {y' : ∀ i, G i → Frame W' i o}
  (hΦ : PreservesFrames Φ θ θ' y y')

include hΦ

namespace PreservesFrames

/-- The images of frames. -/
theorem obj_eq (i : ι) (g : G i) : (y' i g).obj = Φ.obj i o (y i g).obj :=
  (congrArg Prod.fst (hΦ.map_frame i g)).symm

/-- The images of duals. -/
theorem dual_eq (i : ι) (g : G i) : (y' i g).dual = Φ.obj o i (y i g).dual :=
  (congrArg (fun x => x.2.1) (hΦ.map_frame i g)).symm

/-- The images of evaluations. -/
theorem ev_eq (i : ι) (g : G i) : (y' i g).ev = mapArr (Φ.fn i i) (y i g).ev :=
  (congrArg (fun x => x.2.2) (hΦ.map_frame i g)).symm

/-- The images of endomorphisms of `o`. -/
theorem obj_corner (r : W.hom o o) : θ.obj 0 0 r = θ'.obj 0 0 (Φ.obj o o r) := by
  obtain rfl := hΦ.map_corner
  rfl

/-- The images of 1-morphisms between endomorphisms of `o`. -/
theorem mapArr_corner (p : Quiver.Total (W.hom o o)) :
    mapArr (θ.fn 0 0) p = mapArr (θ'.fn 0 0) (mapArr (Φ.fn o o) p) := by
  obtain rfl := hΦ.map_corner
  rfl

/-- The images of words of 2-morphisms between endomorphisms of `o`. -/
theorem mapFun_corner (x : Cells (W.hom o o)) :
    mapFun (θ.fn 0 0) x = mapFun (θ'.fn 0 0) (mapFun (Φ.fn o o) x) := by
  obtain rfl := hΦ.map_corner
  have h : mapFun ((((LinearGrayCat.reindexFunctor fun _ => o).map Φ ≫ θ').fn) 0 0) =
    (mapFun (θ'.fn 0 0)).comp (mapFun (Φ.fn o o)) := Cells.hom_ext fun _ => rfl
  exact DFunLike.congr_fun h x

end PreservesFrames

variable {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {x x' : W.hom i j}
  {U V : (moduleFamily hA).Fun i j}

/-- Images of objects with a common name have a common name. -/
theorem IsNamed.map (h : IsNamed θ y hA x U) : IsNamed θ' y' hA (Φ.obj i j x) U := by
  cases h with
  | one =>
    rw [Φ.obj_unit]
    exact .one i
  | word g r h =>
    have e := Φ.obj_tensor (y i g).obj (W.tensor r (y j h).dual)
    rw [Φ.obj_tensor r, ← hΦ.obj_eq, ← hΦ.dual_eq] at e
    rw [e, hΦ.obj_corner]
    exact .word g _ h

/-- Images of 1-morphisms have the same values. -/
theorem IsImage.map {f : x ⟶ x'} {T : ActedFamily.Trans U V} (h : IsImage θ y f T) :
    IsImage θ' y' (((Φ.fn i j).map x x').obj f) T where
  isColumn l := {
    arr_app := fun g => ((h.isColumn l).arr_app g).trans ((hΦ.mapArr_corner _).trans
      (congrArg (mapArr (θ'.fn 0 0)) ((mapArr_leftArr_rightArr Φ _ _ (arr f)).trans (by
        rw [hΦ.obj_eq, hΦ.dual_eq]
        rfl))))
    cell_nat := fun g g' => ((h.isColumn l).cell_nat g g').trans ((hΦ.mapFun_corner _).trans
      (congrArg (mapFun (θ'.fn 0 0)) ((mapFun_tensorLeft_cross Φ _ _ _).trans (by
        rw [mapArr_rightArr, hΦ.dual_eq, hΦ.ev_eq, hΦ.obj_eq]
        rfl)))) }
  cell_nat l m g := (h.cell_nat l m g).trans ((hΦ.mapFun_corner _).trans
    (congrArg (mapFun (θ'.fn 0 0)) ((mapFun_tensorLeft_cross Φ _ (arr f) _).trans (by
      rw [mapArr_rightArr, hΦ.dual_eq, hΦ.ev_eq, hΦ.obj_eq]
      rfl))))

/-- Images of 2-morphisms have the same values. -/
theorem IsImageTwo.map {f f' : x ⟶ x'} {T T' : ActedFamily.Trans U V} {η : f ⟶ f'} {κ : T ⟶ T'}
    (h : IsImageTwo θ y η κ) : IsImageTwo θ' y' (((Φ.fn i j).map x x').map η) κ := fun l g => by
  rw [h, hΦ.mapFun_corner, Cells.mapFun_tensorLeft, Cells.mapFun_tensorRight, ← hΦ.obj_eq,
    ← hΦ.dual_eq]
  rfl

end FurtherProofs.MultifusionClassification
