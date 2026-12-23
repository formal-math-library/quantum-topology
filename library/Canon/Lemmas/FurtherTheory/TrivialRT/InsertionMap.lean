import Canon.DefectTQFT.Bord.DefectMap
import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.DefectTQFT.TrivialRT.Insertions

/-!
# The data without insertions in the completed data

With point insertions the labels of the trivial Reshetikhin–Turaev theory become labels of its
Euler completion.

## Main definitions

* `FurtherTheory.TrivialRT.Insertions.line w x`: the line label with the insertions of its sheets.
* `FurtherTheory.TrivialRT.Insertions.map w`: the morphism of defect data.
-/

universe u

open DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

namespace FurtherTheory.TrivialRT.Insertions

variable {k : Type u} [Field k] (w : Insertions k)

theorem label_injective {A B : SurfaceAlgebra k} (h : w.label A = w.label B) : A = B :=
  congrArg SurfaceLabel.toSurfaceAlgebra h

/-- The multimodule with the insertions of its sheets and of the regions around it. -/
def line (x : Multimodule k) : LineMultimodule k where
  size := x.size
  sheet i := (w.label (x.sheet i).1, (x.sheet i).2)
  bulk := w.region
  bulk_eq i _ := by simp [Sheet.before, label]
  after_eq i := by simp [Sheet.before, Sheet.after, label]
  carrier := x.carrier
  act := x.act
  act_one := x.act_one
  act_mul := x.act_mul
  act_comm := x.act_comm
  rotate := x.rotation
  rotate_eq_refl := x.rotation_eq_refl
  rotate_add := x.rotation_add
  rotate_act := x.rotation_act

/-- The labels with their insertions. -/
def labelMap : ∀ i, TrivialRT.label k i → trivialRTLabel k i
  | 0 => fun x => x.elim
  | 1 => w.line
  | 2 => w.label
  | 3 => fun _ => ULift.up w.region

/-- The morphism of defect data from the data without insertions to the completed ones. -/
def map : DefectMap (defectData k) (trivialRTData k) where
  label := w.labelMap
  mk_mapLabel i x ε S hS := by
    have key : ∀ R : StratifiedComplex (TrivialRT.label k) (i + 1), Class.mk S = Class.mk R →
        Class.mk (S.mapLabel w.labelMap) = Class.mk (R.mapLabel w.labelMap) := fun R hR =>
      class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hR).mapLabel _)
    match i, x, S, hS, key with
    | 0, x, _, _, _ => exact x.elim
    | 1, x, S, hS, key =>
      have h : (lineSphere x).mapLabel w.labelMap =
          LineMultimodule.lineSphere (P := PointLabel k) (w.line x) := by
        refine (circleSphere_mapLabel w.labelMap _ _).trans (congrArg _ (funext fun i => ?_))
        show ULift.up w.region = ULift.up _
        split_ifs with hi
        · exact congrArg ULift.up (ite_self _).symm
        · rfl
      by_cases hε : ε = 1
      · refine (key _ (hS.trans (if_pos hε))).trans (Eq.trans ?_ (if_pos hε).symm)
        rw [mapLabel_reverse, h]
        rfl
      · exact (key _ (hS.trans (if_neg hε))).trans ((congrArg Class.mk h).trans (if_neg hε).symm)
    | 2, x, S, hS, key =>
      have h : (TrivialRT.surfaceSphere (k := k)).mapLabel w.labelMap =
          DefectTQFT.surfaceSphere (P := PointLabel k) (w.label x) :=
        twoPointSphere_mapLabel w.labelMap _ _
      by_cases hε : ε = 1
      · exact (key _ (hS.trans (if_pos hε))).trans ((congrArg Class.mk h).trans (if_pos hε).symm)
      · refine (key _ (hS.trans (if_neg hε))).trans (Eq.trans ?_ (if_neg hε).symm)
        rw [mapLabel_reverse, h]
        rfl

end FurtherTheory.TrivialRT.Insertions
