/-
A circle just above or just below the surface of a ball.
-/
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.FurtherNotions.BoundaryStrings.Subsystem

/-!
# A circle beside the surface of a ball

The theta graph on the boundary of a ball with the curves of its three faces, and a circle that runs
along two of the three edges between them, on the outer side of the boundary or on the inner one.

## Main definitions

* `FurtherNotions.BoundaryStrings.BallCircle.outerPiece`: the piece of the cut surface that faces the
  outside.
* `FurtherNotions.BoundaryStrings.BallCircle.facesAndCircle`: the curves with the circle.

## Main results

* `FurtherNotions.BoundaryStrings.BallCircle.isSubsystem_keepFace`: the curves of the faces are among
  them.
-/

namespace FurtherNotions.BoundaryStrings.BallCircle

open CombinatorialMapB CombinatorialMapB.ThetaSphere LatticeConjectures

/-- The piece of the surface between the faces. -/
def outerPiece : Quot (ofSystem facialSystem).AreAdjacent :=
  Quot.mk _ ⟨0, false, true, (1 : Fin 3)⟩

/-- The other gaps are not on this piece. -/
theorem val_eq_one {g : (ofSystem facialSystem).Gap} (h : Quot.mk _ g = outerPiece) :
    (g.2.2.2 : ℕ) = 1 := by
  have hf : ∀ a b, (ofSystem facialSystem).AreAdjacent a b →
      ((a.2.2.2 : ℕ) = 1) = ((b.2.2.2 : ℕ) = 1) := by
    rintro a b (rfl | ⟨d, top, rfl, rfl⟩ | ⟨d, top, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) <;> apply propext
    · revert a
      decide +kernel
    · revert d top
      decide +kernel
    · revert d top
      decide +kernel
    · revert x
      decide +kernel
  exact (congrArg (Quot.lift _ hf) h).mpr rfl

/-- All gaps between the points of two faces on an edge are on this piece. -/
theorem mk_eq_outerPiece (d : Fin 6) :
    Quot.mk (ofSystem facialSystem).AreAdjacent ⟨d, false, true, (1 : Fin 3)⟩ = outerPiece := by
  have hr (d : Fin 6) : Quot.mk (ofSystem facialSystem).AreAdjacent ⟨d, false, true, (1 : Fin 3)⟩ =
      Quot.mk _ ⟨thetaSphere.rot (thetaSphere.rot d), false, true, (1 : Fin 3)⟩ :=
    Quot.sound (Or.inr (Or.inr (Or.inr ⟨⟨d, false, true, (0 : Fin 2)⟩, rfl, by revert d; decide⟩)))
  have hf (d : Fin 6) : Quot.mk (ofSystem facialSystem).AreAdjacent ⟨d, false, true, (1 : Fin 3)⟩ =
      Quot.mk _ ⟨thetaSphere.flip d, false, true, (1 : Fin 3)⟩ :=
    Quot.sound (Or.inl (by revert d; decide))
  have h2 := (hr 2).trans (hr 1)
  fin_cases d
  exacts [rfl, hr 1, h2, hf 3, (hf 4).trans (hr 1), (hf 5).trans h2]

/-- The points on an edge: two of the faces in the top sheet, and that of the circle between them or
in the bottom sheet. -/
abbrev circleMid (outer : Bool) (e : Fin 3) (top : Bool) : ℕ :=
  (bif top then 2 else 0) + if e ≠ 2 ∧ top = outer then 1 else 0

/-- The dart and the number of the other end of the chord at a point. The last point of a leg in the
top sheet goes to the first point of the next leg. -/
abbrev circleIndex (outer : Bool) (d : Fin 6) (top : Bool) (i : ℕ) : Fin 6 × ℕ :=
  let r := thetaSphere.rot
  if top ∧ i + 1 = circleMid outer (thetaSphere.edge d) true then (r d, 0)
  else if top ∧ i = 0 then (r (r d), circleMid outer (thetaSphere.edge (r (r d))) true - 1)
  else (if thetaSphere.edge (r d) = 2 then r (r d) else r d, i)

/-- The other end of the chord at a point. -/
def circlePartner (outer : Bool) : thetaSphere.SidePoint (circleMid outer) (fun _ => 0) →
    thetaSphere.SidePoint (circleMid outer) fun _ => 0
  | ⟨d, false, top, i⟩ => ⟨(circleIndex outer d top i).1, false, top,
    ⟨(circleIndex outer d top i).2, by revert outer d top; decide +kernel⟩⟩
  | ⟨_, true, _, i⟩ => i.elim0

/-- Each point is the other end of the chord at its partner. -/
theorem circlePartner_circlePartner (outer : Bool) :
    ∀ x, circlePartner outer (circlePartner outer x) = x := by
  revert outer
  decide +kernel

/-- The curves of the three faces and the circle, `none`. -/
def facesAndCircle (outer : Bool) : PlaquetteCurves thetaSphere (Option (Fin 3)) where
  trivalent := by decide
  mid := circleMid outer
  corner := fun _ => 0
  chord := ⟨circlePartner outer, circlePartner outer, circlePartner_circlePartner outer,
    circlePartner_circlePartner outer⟩
  start p := p.elim ⟨0, false, outer, ⟨outer.toNat, by revert outer; decide⟩⟩ fun p =>
    ⟨Fin.castLE (by decide) p, false, true, ⟨circleMid outer p true - 1, by
      revert outer p; decide +kernel⟩⟩
  chord_chord := by revert outer; decide +kernel
  chord_ne := by revert outer; decide +kernel
  chord_vert := by revert outer; decide +kernel
  chord_sheet := by revert outer; decide +kernel
  noncrossing := by revert outer; decide +kernel
  start_mid := by revert outer; decide +kernel
  cover := cover_of_periodic _ _ 2 (by decide) (by revert outer; decide +kernel)
    (by revert outer; decide +kernel)

/-- The points of the faces when the circle is there: the first one stays the first one, the last
one the last one. -/
def keepFace (outer : Bool) (d : Fin 6) (c top : Bool) :
    Fin (thetaSphere.sidePoints facialMid (fun _ => 0) d c top) ↪o
      Fin (thetaSphere.sidePoints (circleMid outer) (fun _ => 0) d c top) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if (i : ℕ) = 0 then 0 else circleMid outer (thetaSphere.edge d) true - 1, by
      revert outer d c top; decide +kernel⟩)
    (by
      unfold StrictMono
      revert outer d c top
      decide +kernel)

/-- The curves of the faces are among those with the circle. -/
theorem isSubsystem_keepFace (outer : Bool) :
    IsSubsystem some (ofSystem facialSystem) (facesAndCircle outer) (keepFace outer) := by
  revert outer
  refine fun outer => ⟨?_, ?_, ?_⟩ <;> revert outer <;> decide +kernel

end FurtherNotions.BoundaryStrings.BallCircle
