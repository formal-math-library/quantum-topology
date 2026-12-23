/-
The trivial algebroid is realised.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Realized

/-!
# The trivial algebroid

The unit of a linear Gray monoid, with the identity as multiplication, is an algebroid on a set with
one element. It is the algebroid of a frame.

## Main definitions

* `ofCorner D`: a linear Gray monoid is its corner.
* `Algebroid.trivial D`: the trivial algebroid.
* `Frame.trivial W i`: the unit as a frame.

## Main results

* `Algebroid.trivial_eq_map`: the trivial algebroid comes from the trivial frame.
* `Algebroid.isRealized_trivial`: it is realised.
-/

universe w v u

open CategoryTheory Bicategory Limits HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

section

variable {k : Type w} [Field k]

/-- The unit is its own dual. -/
theorem isEvaluation_unit {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i : ι) :
    IsEvaluation D (D.unit i) (D.unit i) (idArr (D.unit i)) := by
  refine ⟨castArr (𝟙 (D.unit i)) (D.unit_tensor _).symm rfl,
    castArr (𝟙 (D.unit i)) rfl (D.unit_tensor _).symm, arr_castArr _ _ _,
    ⟨eqToIso (eq_of_arr ?_)⟩, ⟨eqToIso (eq_of_arr ?_)⟩⟩ <;>
    simpa using congrArg idArr (D.unit_tensor (D.unit i))

variable (D : LinearGrayCat.{w, u} k (Fin 1))

/-- A linear Gray monoid is its corner. -/
def ofCorner : LinearGrayCat.Functor (D.reindex fun _ : Fin 1 => 0) D where
  obj
    | 0, 0 => id
  fn
    | 0, 0 => LinearTwoFun.id _
  obj_unit
    | 0 => rfl
  obj_tensor {i j l} a b := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : l = 0 := Subsingleton.elim _ _
    rfl
  fn_left {i j l} a x y := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : l = 0 := Subsingleton.elim _ _
    rfl
  fn_right {i j l} a x y := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : l = 0 := Subsingleton.elim _ _
    rfl
  fn_interchange {i j l} _ _ _ _ f g := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : l = 0 := Subsingleton.elim _ _
    rfl

/-- The trivial algebroid: the unit with the identity as multiplication. -/
def Algebroid.trivial : Algebroid D PUnit.{v + 1} where
  obj _ _ := D.unit 0
  mul _ _ _ := idArr (D.unit 0)
  assoc _ _ _ _ := idCell (idArr (D.unit 0))
  mul_left _ _ _ := (D.unit_tensor _).symm
  mul_right _ _ _ := rfl
  assoc_dom _ _ _ _ := by
    rw [rightArr_unit, hcomp_id]
    rfl
  assoc_cod _ _ _ _ := by
    rw [leftArr_unit, hcomp_id]
    rfl
  isIso_assoc _ _ _ _ := inferInstanceAs (IsIso (𝟙 _))

/-- Strict functors preserve the trivial algebroid. -/
theorem Algebroid.map_trivial {D D' : LinearGrayCat.{w, u} k (Fin 1)}
    (Φ : LinearGrayCat.Functor D D') : (trivial.{w, v} D).map Φ = trivial D' := by
  refine Algebroid.ext ?_ ?_ ?_
  · funext _ _
    exact Φ.obj_unit 0
  · funext _ _ _
    exact (mapArr_id _ _).trans (congrArg idArr (Φ.obj_unit 0))
  · funext _ _ _ _
    exact (congrArg cell (((Φ.fn 0 0).map _ _).map_id (𝟙 (D.unit 0)))).trans
      (congrArg idCell ((mapArr_id _ _).trans (congrArg idArr (Φ.obj_unit 0))))

end

variable {k : Type u} [Field k] {n : ℕ}

/-- The unit of an object of a Morita context as a frame of the object over itself. -/
def Frame.trivial (W : BimoduleContext k n) (i : Fin (n + 1)) : Frame (gray W) i i :=
  ⟨((gray W).unit i, (gray W).unit i, idArr ((gray W).unit i)), isEvaluation_unit (gray W) i,
    have := W.isInvertible.isFusion i
    have := IsFusion.simple_unit k ((gray W).EndUnit i)
    Simple.not_isZero (MonoidalCategory.tensorUnit ((gray W).EndUnit i))⟩

namespace Algebroid

/-- The algebroid of the trivial frame. -/
theorem ofFrames_trivial (W : BimoduleContext k n) (i : Fin (n + 1)) :
    ofFrames (gray W) i (fun _ : PUnit.{v + 1} => Frame.trivial W i) =
      trivial ((gray W).reindex fun _ : Fin 1 => i) := by
  refine Algebroid.ext ?_ ?_ ?_
  · funext _ _
    exact (gray W).unit_tensor _
  · funext _ _ _
    exact (leftArr_unit _ _).trans (rightArr_unit _ _)
  · funext _ _ _ _
    exact (leftCell_unit _ _).trans ((rightCell_unit _ _).trans
      ((cross_id_left _ _ _).trans (congrArg idCell (leftArr_unit _ _))))

/-- The trivial algebroid is the image of the algebroid of the trivial frame. -/
theorem trivial_eq_map (W : BimoduleContext k n) (i : Fin (n + 1))
    {D : LinearGrayCat.{u, u} k (Fin 1)}
    (Φ : LinearGrayCat.Functor ((gray W).reindex fun _ : Fin 1 => i) D) :
    trivial.{u, v} D = (ofFrames (gray W) i fun _ => Frame.trivial W i).map Φ := by
  rw [ofFrames_trivial, map_trivial]

/-- **The trivial algebroid is realised.** -/
theorem isRealized_trivial (z : BimoduleContext k 0) :
    IsRealized z (trivial.{u, u} (gray z)) := by
  have h1 : IsRealized ((corner 0).obj z) (trivial (gray ((corner 0).obj z))) :=
    ofFrames_trivial z 0 ▸ isRealized_ofFrames z fun _ : PUnit.{u + 1} => Frame.trivial z 0
  have h : corner (k := k) (0 : Fin 1) = 𝟭 _ :=
    congrArg BimoduleContext.reindex (Subsingleton.elim (fun _ : Fin 1 => (0 : Fin 1)) id)
  rw [h] at h1
  exact h1

end Algebroid

end FurtherProofs.MultifusionClassification
