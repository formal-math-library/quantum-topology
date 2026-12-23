/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Frame

/-!
# A code of a link in general position

A link in general position has a code.  The darts at a crossing and the strand in front are read off
the link and the velocities of its diagram.

## Main definitions

* `FurtherTheorems.TangleCobordism.linkFrame`: a link in general position with a code of its diagram.
* `FurtherTheorems.TangleCobordism.exists_dartPoint_eq`, `FurtherTheorems.TangleCobordism.dart_ext`: the
  dart with a given place and direction.
* `FurtherTheorems.TangleCobordism.eq_rot_of_dartPoint_eq`,
  `FurtherTheorems.TangleCobordism.isOver_iff_of_dartPoint_eq`: the next dart, and the strand in front.
-/

open Diagram
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

section Code

variable {n : ℕ}

/-- A code of a plane diagram. -/
noncomputable def diagramCode (D : PlaneDiagram n) : Σ P : PD, P.Orientation :=
  ⟨_, (PD.exists_presents D).choose_spec.choose⟩

/-- A link in general position, with a code placed on its diagram. -/
noncomputable def linkFrame
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {D : PlaneDiagram n} (h : D.IsProjectionOf L) : Knot.Frame (diagramCode D) where
  n := n
  link := L
  diagram := D
  isProjectionOf := h
  comp := (PD.exists_presents D).choose_spec.choose_spec.choose
  par := (PD.exists_presents D).choose_spec.choose_spec.choose_spec.choose
  isMarking := (PD.exists_presents D).choose_spec.choose_spec.choose_spec.choose_spec
  loop := (Finite.equivFinOfCardEq
    (PD.exists_presents D).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.symm).symm

end Code

variable {X : Σ P : PD, P.Orientation} (F : Knot.Frame X) {d e : X.1.Dart} {i j : Fin F.n} {s t : ℝ}

/-- At a point of the link over a crossing there is a dart of either direction. -/
theorem exists_dartPoint_eq (h : F.diagram i s ∈ F.diagram.crossings) (p : Bool) :
    ∃ d, dartPoint F (.inl d) = circlePoint i s ∧ X.2.out d = p := by
  obtain ⟨d, ⟨h1, h2⟩, -⟩ := F.isMarking.existsUnique_dart h p
  exact ⟨d, circlePoint_eq_iff.2 h1, h2⟩

/-- A dart is determined by its place and its direction. -/
theorem dart_ext (h : dartPoint F (.inl d) = dartPoint F (.inl e)) (ho : X.2.out d = X.2.out e) :
    d = e := F.isMarking.dart_ext (circlePoint_eq_iff.1 h) ho

/-- Darts are at one crossing when their places are over one point of the plane. -/
theorem fst_eq_of_dartPoint_eq (hd : dartPoint F (.inl d) = circlePoint i s)
    (he : dartPoint F (.inl e) = circlePoint j t) (h : F.diagram i s = F.diagram j t) :
    d.1 = e.1 := by
  rw [F.isMarking.fst_eq_iff, F.diagram.apply_eq_of_sameParam (circlePoint_eq_iff.1 hd),
    F.diagram.apply_eq_of_sameParam (circlePoint_eq_iff.1 he), h]

/-- The next dart at a crossing is the one whose direction forms a positive pair with that of the
given dart. -/
theorem eq_rot_of_dartPoint_eq (hd : dartPoint F (.inl d) = circlePoint i s)
    (he : dartPoint F (.inl e) = circlePoint j t) (h : F.diagram i s = F.diagram j t)
    (hp : 0 < planeDet (X.2.sgn d • deriv (F.diagram i) s) (X.2.sgn e • deriv (F.diagram j) t)) :
    e = X.1.rot d := by
  refine F.isMarking.eq_rot_of_planeDet_pos (fst_eq_of_dartPoint_eq F he hd h.symm) ?_
  rwa [F.diagram.deriv_eq_of_sameParam (circlePoint_eq_iff.1 hd),
    F.diagram.deriv_eq_of_sameParam (circlePoint_eq_iff.1 he)]

/-- A dart is on the strand in front when its place is above that of the next dart. -/
theorem isOver_iff_of_dartPoint_eq (hd : dartPoint F (.inl d) = circlePoint i s)
    (he : dartPoint F (.inl (X.1.rot d)) = circlePoint j t) :
    X.1.isOver d = true ↔ F.link j t 2 < F.link i s 2 := by
  rw [PD.marking_isOver_iff F.isMarking.1 F.isMarking.2.1 F.isMarking.2.2.1 d,
    F.isProjectionOf.2 _ _ _ _ ((F.isMarking.fst_eq_iff (d := d) (e := X.1.rot d)).1 rfl)
      (PD.marking_not_sameParam F.isMarking.1 F.isMarking.2.1 d.1 d.2),
    PlaneDiagram.link_apply_eq_of_sameParam F.link (circlePoint_eq_iff.1 hd),
    PlaneDiagram.link_apply_eq_of_sameParam F.link (circlePoint_eq_iff.1 he)]

end FurtherTheorems.TangleCobordism
