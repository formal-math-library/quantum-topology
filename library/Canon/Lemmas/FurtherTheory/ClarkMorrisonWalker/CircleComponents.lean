/-
The components of the surfaces between states at the circles of their ends.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.StrandSeams

/-!
# Components at circles

A saddle has Euler characteristic `-1` and joins the circles at the two ends of an arc that it
cuts.

## Main results

* `FurtherTheory.connects_saddleSurface`: a saddle connects its ends.
* `FurtherTheory.upperComp_saddleSurface_smooth`,
  `FurtherTheory.lowerComp_saddleSurface_smooth`: the circles that a saddle joins.
-/

noncomputable section

namespace FurtherTheory

open Diagram Diagram.PD ClarkMorrisonWalker DisorientedSurface Function Sum

section Circle

variable {P : PD} {o : P.Orientation} {s : P.State}

/-- An edge does not leave its circle. -/
theorem cycleAt_edge (x : P.Dart) : cycleAt P o s (inl (P.edge x)) = cycleAt P o s (inl x) :=
  cycleAt_eq_of_circleAt_eq (P.dartCircle_edge s x)

/-- An arc of the smoothing does not leave its circle. -/
theorem cycleAt_smooth (x : P.Dart) : cycleAt P o s (inl (P.smooth s x)) = cycleAt P o s (inl x) :=
  cycleAt_eq_of_circleAt_eq (P.dartCircle_smooth s x)

/-- Edges and arcs of the smoothing connect the darts on one circle. -/
theorem circleSetoid_of_cycleAt_eq {x y : P.Dart}
    (h : cycleAt P o s (inl x) = cycleAt P o s (inl y)) :
    StateCircles.circleSetoid P.edge (P.smooth s) x y := by
  have hc : ∀ p, cycleCircle P o s (cycleAt P o s p) = circleAt P s p := fun p =>
    cycleCircle_pieceCycle (exists_liesOn p).choose_spec
  exact (P.dartCircle_eq_iff_circleSetoid s x y).1
    ((hc (inl x)).symm.trans ((congrArg _ h).trans (hc (inl y))))

end Circle

section Saddle

variable {P : PD} {o : P.Orientation} {s t : P.State}

/-- The points of both ends at one dart are in one component of a saddle. -/
theorem pointComponent_saddleSurface (x : P.Dart) :
    pointComponent (join := fun p q => ∃ x, p = inl x ∧ q = inr x)
        (P.isSeamPairing_saddleMate o s t) (inl (inl x)) =
      pointComponent (P.isSeamPairing_saddleMate o s t) (inr (inl x)) :=
  pointComponent_step _ (.inr (.inr (.inr ⟨_, rfl, rfl⟩)))

/-- A saddle joins the circles over the two ends of an arc of the lower smoothing. -/
theorem upperComp_saddleSurface_smooth (x : P.Dart) :
    (P.saddleSurface o s t).upperComp (cycleAt P o t (inl (P.smooth s x))) =
      (P.saddleSurface o s t).upperComp (cycleAt P o t (inl x)) := by
  refine (endComp_cycleAt _ (inr (inl _))).trans (Eq.trans ?_ (endComp_cycleAt _ (inr _)).symm)
  rw [← pointComponent_saddleSurface, ← pointComponent_saddleSurface]
  exact pointComponent_smooth _ (inl (inl x))

/-- A saddle joins the circles under the two ends of an arc of the upper smoothing. -/
theorem lowerComp_saddleSurface_smooth (x : P.Dart) :
    (P.saddleSurface o s t).lowerComp (cycleAt P o s (inl (P.smooth t x))) =
      (P.saddleSurface o s t).lowerComp (cycleAt P o s (inl x)) := by
  refine (endComp_cycleAt _ (inl (inl _))).trans (Eq.trans ?_ (endComp_cycleAt _ (inl _)).symm)
  rw [pointComponent_saddleSurface, pointComponent_saddleSurface]
  exact pointComponent_smooth _ (inr (inl x))

/-- A saddle over an edge connects its ends and has Euler characteristic `-1`. -/
theorem connects_saddleSurface {c : P.Crossing} (hc : s c = false) (ht : update s c true = t) :
    (P.saddleSurface o s t).Connects ∧ (P.saddleSurface o s t).eulerChar = -1 := by
  subst ht
  have h : (P.saddleSurface o s (update s c true)).degree =
      (P.saddleSurface o s (update s c true)).eulerChar := by
    rw [degree, sub_eq_self, mul_eq_zero]
    exact .inr (finsum_eq_zero_of_forall_eq_zero fun _ => rfl)
  have : Unique {c' : P.Crossing // s c' ≠ update s c true c'} :=
    { default := ⟨c, by simp [hc]⟩
      uniq := fun c' => Subtype.ext (by_contra fun h => c'.2 (by simp [h])) }
  refine ⟨(isTight_saddleSurface P o s c hc).toConnects, ?_⟩
  rw [← h, degree_saddleSurface, Nat.card_unique]
  rfl

end Saddle

end FurtherTheory
