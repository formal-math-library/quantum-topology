/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Khovanov.ArcAlgebra.Link

/-!
# Links are the tangles without end points

The diagrams of tangles without end points are the diagrams of links, and both have the same
orientations.
-/

namespace KhovanovArc

open TangleB

/-- **A tangle diagram without end points is a link diagram**: it comes from exactly one code of a
link diagram. -/
theorem existsUnique_linkTangle_eq (T : PD (2 * 0) (2 * 0)) : ∃! D : Diagram.PD, linkTangle D = T :=
  ⟨PD.toLinkCode T, PD.ofLinkCode_toLinkCode T, fun D h =>
    (PD.toLinkCode_ofLinkCode D).symm.trans (congrArg PD.toLinkCode h)⟩

/-- The orientations of a link diagram are those of the tangle diagram. -/
theorem linkTangleOrientation_bijective (D : Diagram.PD) :
    Function.Bijective (linkTangleOrientation : D.Orientation → (linkTangle D).Orientation) := by
  refine ⟨fun o o' h => ?_, fun o => ?_⟩
  · have h₁ := congrArg PD.Orientation.out h
    have h₂ := congrArg PD.Orientation.loopDir h
    cases o
    cases o'
    congr
    exact funext fun d => congrFun h₁ (.inl d)
  · refine ⟨⟨fun d => o.out (.inl d), fun d => o.out_edge (.inl d), o.out_opp, o.loopDir⟩, ?_⟩
    cases o
    rw [linkTangleOrientation]
    congr
    funext d
    rcases d with d | d | d
    exacts [rfl, d.elim0, d.elim0]

end KhovanovArc
