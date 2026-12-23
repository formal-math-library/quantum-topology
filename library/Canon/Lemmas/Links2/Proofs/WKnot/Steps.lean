import Canon.Lemmas.Links2.Proofs.WKnot.Moves
import Canon.Published2.WKnot.Moves

/-!
# Steps and moves of long w-knot diagrams

A step between Gauss diagrams of the proofs renames the arrows or is one of the official moves, and
every official move comes from a step in one of the two directions.  The steps and the official
moves generate the same equivalence of diagrams.

## Main results

* `Published2.Links.WKnot.eq_or_isMove_of_step`: a step is a renaming or a move.
* `Published2.Links.WKnot.isStep_iff`: the pairs of diagrams that differ by a step.
* `Published2.Links.WKnot.eqvGen_isMove_iff`: the equivalences that they generate agree.
-/

namespace Published2.Links.WKnot

open Canon.FiniteType.WKnot (GaussDiagram)
open _root_.WKnot (LongGaussDiagram)
open Published2.WKnot (IsMove)

/-- A step between diagrams renames the arrows, which the official diagram does not see, or is an
official move. -/
theorem eq_or_isMove_of_step {D D' : GaussDiagram} (h : D.Step D') :
    toLong D = toLong D' ∨ IsMove (toLong D) (toLong D') := by
  cases h with
  | relabel f inj ends_eq sign_eq => exact Or.inl (toLong_eq_iff.2 ⟨f, inj, ends_eq, sign_eq⟩)
  | r1s u v a h h' hs => exact Or.inr (Or.inl (r1sMove_toLong h h' hs))
  | r2 outer order a b under hu h h' hab hs =>
    exact Or.inr (Or.inr (Or.inl (r2Move_toLong hu h h' hab hs)))
  | r3 outer order a b c top middle bottom ht hm hb h h' hs =>
    exact Or.inr (Or.inr (Or.inr (Or.inl (r3Move_toLong ht hm hb h h' hs))))
  | oc u v a b h h' hs => exact Or.inr (Or.inr (Or.inr (Or.inr (ocMove_toLong h h' hs))))

/-- **Steps are renamings and official moves**: two official diagrams differ by a step of the
proofs, in one of the two directions, exactly when they are equal or differ by an official move, in
one of the two directions. -/
theorem isStep_iff (G G' : LongGaussDiagram) :
    IsStep G G' ↔ G = G' ∨ IsMove G G' ∨ IsMove G' G := by
  constructor
  · rintro ⟨D, D', rfl, rfl, h | h⟩
    · exact (eq_or_isMove_of_step h).imp_right .inl
    · exact (eq_or_isMove_of_step h).imp Eq.symm .inr
  · rintro (rfl | h | h)
    · obtain ⟨f, inj, ends_eq, sign_eq⟩ := toLong_eq_iff.1 (rfl : toLong (ofLong G) = _)
      exact ⟨_, _, toLong_ofLong G, toLong_ofLong G, .inl (.relabel _ _ f inj ends_eq sign_eq)⟩
    · exact isStep_of_wMove h
    · obtain ⟨D, D', h₁, h₂, h⟩ := isStep_of_wMove h
      exact ⟨D', D, h₂, h₁, h.symm⟩

/-- **The steps of the proofs and the official moves generate the same equivalence of
diagrams.** -/
theorem eqvGen_isMove_iff (D D' : GaussDiagram) :
    Relation.EqvGen IsMove (toLong D) (toLong D') ↔ Relation.EqvGen GaussDiagram.Step D D' := by
  refine Iff.trans ?_ Quot.eq
  exact Quot.eq.symm.trans (longWKnotEquiv.injective.eq_iff (a := D.knot) (b := D'.knot))

end Published2.Links.WKnot
