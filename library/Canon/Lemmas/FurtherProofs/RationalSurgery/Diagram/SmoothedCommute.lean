/-
Oriented smoothings commute with crossing changes and with each other.
-/
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentValue

/-!
# Oriented smoothings commute with crossing changes and with each other

The computation of the value of an oriented diagram by switching crossings meets the same diagram
along different routes: a crossing is smoothed before or after another one is changed or
smoothed.  This file shows that the oriented diagrams reached are the same, up to the identity
relabelling.

## Main results

* `LinkPoly.Descent.isoCarrying_smoothed_switched`: changing a crossing and then smoothing another
  one gives the smoothing with the crossing changed.
* `LinkPoly.Descent.isoCarrying_smoothed_switched_self`: a crossing and the changed crossing have
  the same oriented smoothing.
* `LinkPoly.Descent.isoCarrying_smoothed_smoothed`: the oriented smoothings of two crossings
  commute.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

namespace Descent

open _root_.Diagram PD

/-- Two equal codes with the same directions on their darts differ by a relabelling. -/
theorem isoCarrying_of_eq {D D' : PD} (h : D = D') (dir : D.Dart → Bool) (dir' : D'.Dart → Bool)
    (hdir : ∀ (c : D.Crossing) (i : ZMod 4),
      dir' (Fin.cast (congrArg PD.numCrossings h) c, i) = dir (c, i)) :
    IsoCarrying D D' dir dir' := by
  subst h
  obtain rfl : dir' = dir := funext fun d => hdir d.1 d.2
  exact IsoCarrying.refl _ _

/-- The directions of the smoothed diagram are those of the diagram. -/
theorem out_smoothed (X : Σ D : PD, D.Orientation) (c : X.1.Crossing)
    (x : (smoothed X c).1.Dart) :
    (smoothed X c).2.out x = X.2.out (X.1.resolveDart c (X.1.orientedState X.2 c) x) :=
  (isInduced_smoothed X c).1 x

/-- A crossing change keeps the smoothings that respect the orientation at the other
crossings. -/
theorem orientedState_switched_of_ne {X : Σ D : PD, D.Orientation} {c f : X.1.Crossing}
    (h : f ≠ c) : (switched X f).1.orientedState (switched X f).2 c = X.1.orientedState X.2 c := by
  refine ((switched X f).1.orientedState_apply (switched X f).2 c).trans ?_
  rw [X.1.orientedState_apply X.2 c]
  show ((X.2.out (c, 0) == X.2.out (c, 1)) == (X.1.crossingChange f).oddOver c) =
    ((X.2.out (c, 0) == X.2.out (c, 1)) == X.1.oddOver c)
  rw [oddOver_crossingChange, if_neg (Ne.symm h)]

/-- The smoothing that respects the orientation at a crossing of the smoothed diagram is the one
at the crossing of the diagram from which it comes. -/
theorem orientedState_smoothed (X : Σ D : PD, D.Orientation) (c : X.1.Crossing)
    (y : (smoothed X c).1.Crossing) :
    (smoothed X c).1.orientedState (smoothed X c).2 y = X.1.orientedState X.2 (skip c y) := by
  refine ((smoothed X c).1.orientedState_apply (smoothed X c).2 y).trans ?_
  rw [X.1.orientedState_apply X.2 (skip c y), out_smoothed X c (y, 0), out_smoothed X c (y, 1)]
  rfl

/-- **K2a.**  Changing the crossing `f` and then smoothing another crossing `c` gives the
smoothing at `c` with the crossing coming from `f` changed, with the same directions. -/
theorem isoCarrying_smoothed_switched {X : Σ D : PD, D.Orientation} {c f : X.1.Crossing}
    (h : f ≠ c) :
    IsoCarrying (smoothed (switched X f) c).1 (switched (smoothed X c) (unskip c f h)).1
      (smoothed (switched X f) c).2.out (switched (smoothed X c) (unskip c f h)).2.out := by
  have hD : (smoothed (switched X f) c).1 = (switched (smoothed X c) (unskip c f h)).1 := by
    rw [smoothed_fst, orientedState_switched_of_ne h]
    exact X.1.resolve_crossingChange_of_ne h _
  refine isoCarrying_of_eq hD _ _ fun y i => ?_
  have h1 := out_smoothed (switched X f) c (y, i)
  rw [orientedState_switched_of_ne h] at h1
  exact (out_smoothed X c (y, i)).trans h1.symm

/-- **K2b.**  The smoothing that respects the orientation is the same oriented diagram for a
crossing and for the changed crossing. -/
theorem isoCarrying_smoothed_switched_self (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    IsoCarrying (smoothed (switched X c) c).1 (smoothed X c).1
      (smoothed (switched X c) c).2.out (smoothed X c).2.out := by
  have hD : (smoothed (switched X c) c).1 = (smoothed X c).1 :=
    X.1.resolve_crossingChange_orientedState c X.2
  refine isoCarrying_of_eq hD _ _ fun y i => ?_
  exact (out_smoothed X c (y, i)).trans (out_smoothed (switched X c) c (y, i)).symm

/-- **K3.**  The smoothings of two different crossings that respect the orientation commute:
smoothing `c` and then the crossing coming from `f` gives the same oriented diagram as smoothing
`f` and then the crossing coming from `c`. -/
theorem isoCarrying_smoothed_smoothed {X : Σ D : PD, D.Orientation} {c f : X.1.Crossing}
    (h : f ≠ c) :
    IsoCarrying (smoothed (smoothed X c) (unskip c f h)).1
      (smoothed (smoothed X f) (unskip f c h.symm)).1
      (smoothed (smoothed X c) (unskip c f h)).2.out
      (smoothed (smoothed X f) (unskip f c h.symm)).2.out := by
  have hc : (smoothed X c).1.orientedState (smoothed X c).2 (unskip c f h) =
      X.1.orientedState X.2 f :=
    (orientedState_smoothed X c _).trans (congrArg (X.1.orientedState X.2) (skip_unskip c f h))
  have hf : (smoothed X f).1.orientedState (smoothed X f).2 (unskip f c h.symm) =
      X.1.orientedState X.2 c :=
    (orientedState_smoothed X f _).trans
      (congrArg (X.1.orientedState X.2) (skip_unskip f c h.symm))
  have e1 : (smoothed (smoothed X c) (unskip c f h)).1 =
      (X.1.resolve c (X.1.orientedState X.2 c)).resolve (unskip c f h)
        (X.1.orientedState X.2 f) :=
    congrArg ((X.1.resolve c (X.1.orientedState X.2 c)).resolve (unskip c f h)) hc
  have e2 : (smoothed (smoothed X f) (unskip f c h.symm)).1 =
      (X.1.resolve f (X.1.orientedState X.2 f)).resolve (unskip f c h.symm)
        (X.1.orientedState X.2 c) :=
    congrArg ((X.1.resolve f (X.1.orientedState X.2 f)).resolve (unskip f c h.symm)) hf
  have hD : (smoothed (smoothed X c) (unskip c f h)).1 =
      (smoothed (smoothed X f) (unskip f c h.symm)).1 :=
    e1.trans ((X.1.resolve_resolve_comm h.symm _ _).trans e2.symm)
  refine isoCarrying_of_eq hD _ _ fun y i => ?_
  have h1 : (smoothed (smoothed X c) (unskip c f h)).2.out (y, i) =
      X.2.out (skip c (skip (unskip c f h) y), i) :=
    (out_smoothed (smoothed X c) (unskip c f h) (y, i)).trans (out_smoothed X c _)
  have h2 : (smoothed (smoothed X f) (unskip f c h.symm)).2.out (y, i) =
      X.2.out (skip f (skip (unskip f c h.symm) y), i) :=
    (out_smoothed (smoothed X f) (unskip f c h.symm) (y, i)).trans (out_smoothed X f _)
  exact h2.trans ((congrArg (fun z => X.2.out (z, i)) (skip_skip_comm c f h.symm y).symm).trans
    h1.symm)

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
