import Canon.DefectTQFT.TrivialRT.EulerData
import Canon.Lemmas.FurtherTheory.TrivialRT.InsertionMap

/-!
# The completed data without points between the uncompleted and the completed data

With point insertions the labels of the trivial Reshetikhin–Turaev theory become labels of its
Euler completion, and these stay labels when points are added.

## Main definitions

* `FurtherTheory.TrivialRT.Insertions.eulerMap w`: the morphism from the data without insertions.
* `FurtherTheory.TrivialRT.toPointed k`: the morphism to the data with points.
-/

universe u

open DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

namespace FurtherTheory.TrivialRT

/-- The morphism of defect data that adds the labels of points. -/
def toPointed (k : Type u) [Field k] : DefectMap (eulerRTData k) (trivialRTData k) where
  label := higherLabel
  mk_mapLabel := mapLabel_higherLabel_adjacency k

variable {k : Type u} [Field k]

theorem toPointed_injective (i : Fin 4) : Function.Injective ((toPointed k).label i) :=
  match i with
  | 0 => fun x => x.elim
  | 1 => fun _ _ h => h
  | 2 => fun _ _ h => h
  | 3 => fun _ _ h => h

namespace Insertions

variable (w : Insertions k)

/-- The labels with their insertions. -/
def eulerLabel : ∀ i, TrivialRT.label k i → (eulerRTData k).Label i
  | 0 => fun x => x.elim
  | 1 => w.line
  | 2 => w.label
  | 3 => fun _ => ULift.up w.region

/-- The morphism of defect data from the data without insertions to the completed ones. -/
def eulerMap : DefectMap (defectData k) (eulerRTData k) where
  label := w.eulerLabel
  mk_mapLabel i x ε S hS := by
    have key : ∀ R : StratifiedComplex (TrivialRT.label k) (i + 1), Class.mk S = Class.mk R →
        Class.mk (S.mapLabel w.eulerLabel) = Class.mk (R.mapLabel w.eulerLabel) := fun R hR =>
      class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hR).mapLabel _)
    match i, x, S, hS, key with
    | 0, x, _, _, _ => exact x.elim
    | 1, x, S, hS, key =>
      have h : (lineSphere x).mapLabel w.eulerLabel =
          LineMultimodule.lineSphere (P := PEmpty.{u + 2}) (w.line x) := by
        refine (circleSphere_mapLabel w.eulerLabel _ _).trans (congrArg _ (funext fun i => ?_))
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
      have h : (TrivialRT.surfaceSphere (k := k)).mapLabel w.eulerLabel =
          DefectTQFT.surfaceSphere (P := PEmpty.{u + 2}) (w.label x) :=
        twoPointSphere_mapLabel w.eulerLabel _ _
      by_cases hε : ε = 1
      · exact (key _ (hS.trans (if_pos hε))).trans ((congrArg Class.mk h).trans (if_pos hε).symm)
      · refine (key _ (hS.trans (if_neg hε))).trans (Eq.trans ?_ (if_neg hε).symm)
        rw [mapLabel_reverse, h]
        rfl

end Insertions

end FurtherTheory.TrivialRT
