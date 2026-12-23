/-
Drawn diagrams with moved corners.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs

/-!
# Moved corners

A drawn diagram is determined by its combinatorics and the points where its segments start.
Other such points, when segments through them form a diagram, give the repositioned diagram: it
has the same segments and crossings, with the same numbers.

## Main definitions

* `FloerLinks.SameLink.IsPosition`: the points form a diagram.
* `FloerLinks.SameLink.reposition`: the diagram.

## Main results

* `FloerLinks.SameLink.isPosition_tail`: a diagram is in position.
* `FloerLinks.SameLink.reposition_tail`: it is its own repositioning.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram}

/-- The segment `e` with the starts of the segments moved to the points `T`. -/
def movedSegment (D : DrawnDiagram) (T : Fin D.numEdges → ℝ × ℝ) (e : Fin D.numEdges) :
    Set (ℝ × ℝ) :=
  segment ℝ (T e) (T (D.succEdge e))

/-- The ends of the crossing `c` with the starts of the segments moved to the points `T`. -/
def movedCorners (D : DrawnDiagram) (T : Fin D.numEdges → ℝ × ℝ) (c : Fin D.numCrossings) :
    Set (ℝ × ℝ) :=
  {T (D.overEdge c), T (D.succEdge (D.overEdge c)), T (D.underEdge c),
    T (D.succEdge (D.underEdge c))}

/-- With the combinatorics of `D` and the starts of its segments at the points `T` the segments
form a drawn diagram. -/
structure IsPosition (D : DrawnDiagram) (T : Fin D.numEdges → ℝ × ℝ) : Prop where
  /-- The points differ. -/
  injective : Function.Injective T
  /-- The two segments of a crossing cross. -/
  crosses : ∀ c, det2 (T (D.succEdge (D.overEdge c)) - T (D.overEdge c))
      (T (D.succEdge (D.underEdge c)) - T (D.underEdge c)) ≠ 0 ∧
    (openSegment ℝ (T (D.overEdge c)) (T (D.succEdge (D.overEdge c))) ∩
      openSegment ℝ (T (D.underEdge c)) (T (D.succEdge (D.underEdge c)))).Nonempty
  /-- Other segments meet at most in common ends. -/
  meet : ∀ e e', e ≠ e' →
    (∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = e') ∧ ¬(D.overEdge c = e' ∧ D.underEdge c = e)) →
    movedSegment D T e ∩ movedSegment D T e' ⊆
      ({T e, T (D.succEdge e)} : Set (ℝ × ℝ)) ∩ {T e', T (D.succEdge e')}
  /-- The quadrilateral of a crossing meets other segments at most in common ends. -/
  quad_edge : ∀ c e, e ≠ D.overEdge c → e ≠ D.underEdge c →
    convexHull ℝ (movedCorners D T c) ∩ movedSegment D T e ⊆
      movedCorners D T c ∩ {T e, T (D.succEdge e)}
  /-- Quadrilaterals meet at most in common ends. -/
  quad_quad : ∀ c c', c ≠ c' →
    convexHull ℝ (movedCorners D T c) ∩ convexHull ℝ (movedCorners D T c') ⊆
      movedCorners D T c ∩ movedCorners D T c'

/-- No segment follows itself. -/
theorem succEdge_ne (D : DrawnDiagram) (e : Fin D.numEdges) : D.succEdge e ≠ e := fun h =>
  D.tail_ne_head e ((congrArg D.tail h).symm.trans (D.tail_succEdge e))

/-- The diagram with the starts of the segments at given points. -/
def reposition (D : DrawnDiagram) (T : Fin D.numEdges → ℝ × ℝ) (hT : IsPosition D T) :
    DrawnDiagram where
  numEdges := D.numEdges
  tail := T
  head e := T (D.succEdge e)
  colour := D.colour
  colour_pos := D.colour_pos
  tail_ne_head e h := succEdge_ne D e (hT.injective h).symm
  existsUnique_next e := ⟨D.succEdge e, rfl, fun _ h => hT.injective h⟩
  existsUnique_prev e := ⟨D.succEdge.symm e, congrArg T (D.succEdge.apply_symm_apply e),
    fun _ h => D.succEdge.injective ((hT.injective h).trans (D.succEdge.apply_symm_apply e).symm)⟩
  colour_next e e' h := D.colour_next e e' (by rw [hT.injective h]; exact D.tail_succEdge e)
  numCrossings := D.numCrossings
  overEdge := D.overEdge
  underEdge := D.underEdge
  crossing_injective := D.crossing_injective
  crosses := hT.crosses
  meet := hT.meet
  quad_edge := hT.quad_edge
  quad_quad := hT.quad_quad

variable {T : Fin D.numEdges → ℝ × ℝ} {hT : IsPosition D T}

/-- Colours are kept. -/
theorem isUncoloured_reposition (hD : D.IsUncoloured) : (reposition D T hT).IsUncoloured := hD

/-- Crossings stay apart. -/
theorem crossingsApart_reposition (hD : CrossingsApart D) :
    CrossingsApart (reposition D T hT) := fun e e' h =>
  hD e e' (by rw [hT.injective h]; exact D.tail_succEdge e)

/-- A diagram is in position. -/
theorem isPosition_tail (D : DrawnDiagram) : IsPosition D D.tail where
  injective a b h := by
    obtain ⟨z, hz, -⟩ := D.existsUnique_prev a
    exact (D.existsUnique_next z).unique hz.symm (h.symm.trans hz.symm)
  crosses c := by simpa only [D.tail_succEdge] using D.crosses c
  meet e e' hne hc := by simpa only [movedSegment, D.tail_succEdge] using D.meet e e' hne hc
  quad_edge c e h h' := by
    simpa only [movedSegment, movedCorners, D.tail_succEdge] using D.quad_edge c e h h'
  quad_quad c c' h := by
    simpa only [movedCorners, D.tail_succEdge] using D.quad_quad c c' h

/-- A diagram is the diagram with the starts of its segments where they are. -/
theorem reposition_tail (D : DrawnDiagram) : reposition D D.tail (isPosition_tail D) = D := by
  have h : (fun e => D.tail (D.succEdge e)) = D.head := funext D.tail_succEdge
  obtain ⟨⟩ := D
  simp only [reposition]
  congr 1

end FloerLinks.SameLink
