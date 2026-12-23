import Canon.Lemmas.FurtherTheory.DefectMap.Composite
import Canon.Lemmas.FurtherTheory.PointDefects.PointFree

/-!
# Morphisms out of defect data with points

A morphism of defect data without points extends over added points when each gets a label with the
same sphere.

* `FurtherTheory.extendPoints g q hq`: the extension.
* `FurtherTheory.extendPointsIso g q hq`: on bordisms without points its functor is that of `g`.
-/

open CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {D D' : DefectData.{u} (n + 1)} [IsEmpty (D.Label 0)] {P : Type u}
  {σ : P → PointSphere D} (g : DefectMap D D') (q : P → D'.Label 0)

/-- The sphere around a positive point. -/
theorem adjacency_withPoints_one (x : P) : (withPoints σ).adjacency 0 x 1 =
    Class.mk ((σ x).1.complex.mapLabel (toPointedLabel P)) :=
  if_pos (c := (1 : ℤˣ) = 1)
    (e := Class.mk ((σ x).1.complex.mapLabel (toPointedLabel P)).reverse) rfl

/-- The sphere around a negative point. -/
theorem adjacency_withPoints_neg_one (x : P) : (withPoints σ).adjacency 0 x (-1) =
    Class.mk ((σ x).1.complex.reverse.mapLabel (toPointedLabel P)) :=
  ((withPoints σ).adjacency_neg 0 x).trans ((congrArg _ (adjacency_withPoints_one x)).trans
    (congrArg _ (mapLabel_reverse _ _).symm))

/-- The labels of the data with points go to those of `D'`, the points by `q`. -/
def extendLabel : ∀ i, pointedLabel D P i → D'.Label i :=
  Fin.cases q fun j => g.label j.succ

/-- On labels of `D` this is `g`. -/
theorem extendLabel_toPointedLabel (i : Fin (n + 2)) (x : D.Label i) :
    extendLabel g q i (toPointedLabel P i x) = g.label i x := by
  induction i using Fin.cases with
  | zero => exact isEmptyElim (α := D.Label 0) x
  | succ i => rfl

/-- A complex of `D` read in the data with points and then in `D'`. -/
theorem mapLabel_extendLabel {c : ℕ} (S : StratifiedComplex D.Label c) :
    (S.mapLabel (toPointedLabel P)).mapLabel (extendLabel g q) = S.mapLabel g.label :=
  (mapLabel_mapLabel _ _ S).trans
    (congrArg (fun f => S.mapLabel f) (funext fun i => funext (extendLabel_toPointedLabel g q i)))

/-- The extension of a morphism of defect data over added points. -/
def extendPoints (hq : ∀ x, Class.mk ((σ x).1.complex.mapLabel g.label) = D'.adjacency 0 (q x) 1) :
    DefectMap (withPoints σ) D' where
  label := extendLabel g q
  mk_mapLabel i x ε S hS := by
    have key : ∀ R : StratifiedComplex D.Label (i + 1),
        Class.mk S = Class.mk (R.mapLabel (toPointedLabel P)) →
          Class.mk (S.mapLabel (extendLabel g q)) = Class.mk (R.mapLabel g.label) := fun R hR =>
      (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hR).mapLabel _)).trans
        (congrArg _ (mapLabel_extendLabel g q R))
    induction i using Fin.cases with
    | zero =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact (key _ (hS.trans (adjacency_withPoints_one x))).trans (hq x)
      · exact (key _ (hS.trans (adjacency_withPoints_neg_one x))).trans
          ((congrArg Class.mk (mapLabel_reverse g.label _)).trans
            ((congrArg Class.reverse (hq x)).trans (D'.adjacency_neg 0 (q x)).symm))
    | succ i =>
      obtain ⟨R, hR⟩ := (D.adjacency i.succ x ε).exists_rep
      exact (key R (hS.trans (congrArg _ hR.symm))).trans (g.mk_mapLabel i.succ x ε R hR)

/-- On bordisms without points the functor of the extension is that of `g`. -/
def extendPointsIso
    (hq : ∀ x, Class.mk ((σ x).1.complex.mapLabel g.label) = D'.adjacency 0 (q x) 1) :
    (addPoints σ).functor ⋙ (extendPoints g q hq).functor ≅ g.functor :=
  DefectMap.compIso _ _ _ (extendLabel_toPointedLabel g q)

instance (hq : ∀ x, Class.mk ((σ x).1.complex.mapLabel g.label) = D'.adjacency 0 (q x) 1) :
    NatTrans.IsMonoidal (extendPointsIso (σ := σ) g q hq).hom :=
  DefectMap.isMonoidal_compIso _ _ _ (extendLabel_toPointedLabel g q)

end FurtherTheory
