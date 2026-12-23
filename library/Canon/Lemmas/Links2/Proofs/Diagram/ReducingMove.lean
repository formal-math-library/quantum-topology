/-
Defects and moves of Vogel's algorithm.
-/
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.Vogel.BraidFormCircles
import Canon.Lemmas.Links2.Proofs.Diagram.BigonPush
import Canon.Lemmas.Links2.YamadaVogel.Region
import Canon.Published2.YamadaVogel.ReducingMove
import Canon.Published2.YamadaVogel.SeifertPermutation

/-!
# Defects and moves of Vogel's algorithm

In the proof of Vogel's theorem a defect is a face with two arcs in its boundary that run the same
way around it and lie on different Seifert circles.  Such a pair of arcs is joined by an official
reducing arc, and the moves of the proof are the official reducing moves.

## Main results

* `Published2.Links.YamadaVogel.seifertPerm_eq`: the step along the Seifert circles.
* `Published2.Links.YamadaVogel.isDefectPair_iff`: defects and reducing arcs.
* `Published2.Links.YamadaVogel.hasDefect_iff`: diagrams with a defect.
* `Published2.Links.YamadaVogel.isReducingMove_iff`: the moves, up to the names of the crossings.
-/

open Diagram

namespace Published2.Links.YamadaVogel

variable {D : PD} {o : D.Orientation}

/-- **The step along the Seifert circles** is the official one. -/
theorem seifertPerm_eq (D : PD) (o : D.Orientation) :
    D.seifertPerm o = Published2.YamadaVogel.seifertPerm D o :=
  rfl

/-- **Defects.**  Two darts form a defect in the sense of the proofs exactly when an arc between
their edges is an official reducing arc. -/
theorem isDefectPair_iff {a b : D.Dart} :
    D.IsDefectPair o a b ↔ Published2.YamadaVogel.IsReducingArc D o a b := by
  refine and_congr_right fun h => ⟨fun ⟨ho, hs⟩ => ?_, fun hi => ?_⟩
  · exact (Published2.YamadaVogel.isIncoherent_iff_of_sameCycle
      (fun hc => hs (D.sameCycle_of_dartCircle_eq o ho hc)) h).2 ho
  · exact ⟨(Published2.YamadaVogel.isIncoherent_iff_of_sameCycle hi.1 h).1 hi,
      fun hs => hi.1 ((D.dartCircle_eq_iff _ a b).2 (.inl hs))⟩

/-- A diagram has a defect in the sense of the proofs exactly when it has an official defect
region. -/
theorem hasDefect_iff : D.HasDefect o ↔ Published2.YamadaVogel.HasDefectRegion D o :=
  exists₂_congr fun _ _ => isDefectPair_iff

/-- **Vogel's moves.**  The official reducing moves are the moves of the proofs, up to the names of
the crossings and of their ends. -/
theorem isReducingMove_iff {X Y : Σ D : PD, D.Orientation} :
    Published2.YamadaVogel.IsReducingMove X Y ↔
      ∃ Z, PD.IsVogelStep X Z ∧ PD.IsoCarrying Z.1 Y.1 Z.2.out Y.2.out := by
  constructor
  · rintro ⟨a, b, above, h, hY⟩
    have h' := isDefectPair_iff.2 h
    exact ⟨_, ⟨a, b, above, h', rfl⟩, (BigonMove.isoCarrying_vogelPush h' above).trans hY⟩
  · rintro ⟨_, ⟨a, b, above, h, rfl⟩, hY⟩
    exact ⟨a, b, above, isDefectPair_iff.1 h,
      (BigonMove.isoCarrying_vogelPush h above).symm.trans hY⟩

end Published2.Links.YamadaVogel
