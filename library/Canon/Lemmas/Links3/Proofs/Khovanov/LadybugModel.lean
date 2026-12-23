import Canon.Lemmas.Links3.Proofs.Khovanov.Ladybug
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Soundness

/-!
# Ladybug configurations in the tables of circles

A proof of the library checks the squares of all small planar diagrams by a computation on tables
that list the circles of every state as bit masks. On the table of a planar diagram its test for
ladybug configurations gives the official ladybug configurations of the diagram read as a code.
-/

open Canon.LinkHomology Canon.LinkHomology.SquareModel Diagram Diagram.PD

namespace Published3.Links.Ladybug

/-- The tables of circles of a planar diagram with two or three crossings pass the checks. -/
theorem isValid_circleTables {E : Canon.UnorientedDiagram} (h : E.IsPlanar)
    (hn : E.numCrossings = 2 ∨ E.numCrossings = 3) :
    isValid (edgeCode E) E.numCrossings (circleTables E) = true := by
  rcases hn with hn | hn
  · have hOK := squareOK_edgeCode h hn
    rw [squareOK, forced_eq, forced_eq, ← circleTables_two hn, Bool.and_eq_true] at hOK
    rw [hn]
    exact hOK.1
  · have hOK := hexagonOK_edgeCode h hn
    rw [hexagonOK, forced_eq, forced_eq, show allCircles (edgeCode E) 3 8 = circleTables E by
      rw [circleTables, hn]; norm_num, Bool.and_eq_true] at hOK
    rw [hn]
    exact hOK.1

/-- **Ladybug configurations in the tables of circles.** For a planar diagram with two or three
crossings, and two of its crossings that a state smooths in the first way, the test on the tables of
circles says whether they form a ladybug configuration in the official sense. -/
theorem isLadybug_circleTables_iff (E : Canon.UnorientedDiagram) (h : E.IsPlanar)
    (hn : E.numCrossings = 2 ∨ E.numCrossings = 3) (s : (ofUnoriented E h).State)
    {a b : (ofUnoriented E h).Crossing} (hab : a ≠ b) (ha : s a = false) (hb : s b = false) :
    SquareModel.isLadybug (atState (circleTables E) (stateIndex (trueSet s)))
        (atState (circleTables E) (stateIndex (insert a (trueSet s)))) a b = true ↔
      KhovanovB.IsLadybug (ofUnoriented E h) s a b := by
  have ha' : a ∉ trueSet s := by simp [trueSet, ha]
  have hb' : b ∉ trueSet s := by simp [trueSet, hb]
  rw [isLadybug_ofUnoriented_iff]
  refine (SquareModel.isLadybug_iff (isCircleTable (by omega) (isValid_circleTables h hn)
    ha')).trans ?_
  refine (and_congr (E.circleThrough_eq_iff _).symm (and_congr (E.circleThrough_eq_iff _).symm
    (and_congr (E.circleThrough_eq_iff _).symm (not_congr (E.circleThrough_eq_iff _).symm)))).trans
      ⟨fun H => ⟨hab, ha', hb', H⟩, fun H => H.2.2.2⟩

end Published3.Links.Ladybug
