import Canon.Bridge.Proofs.LinkHomology.Generators

/-!
# The circles of a smoothed diagram

In the proofs a circle of a state is the set of the slots on it, or a free circle,
`Canon.UnorientedDiagram.Circle`; officially it is named by its first dart, or is a component
without crossings, `Diagram.PD.Circle`. For every planar code and every state the two sets of
circles are in bijection, in such a way that the circles through every edge-end correspond.

## Main result

* `Published2.Links.Diagram.existsUnique_circleEquiv`: there is exactly one such bijection.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

/-- For every planar code and every state, given by its set `B` of crossings with the `B`-smoothing
or by the function `s` that is true on `B`, there is exactly one bijection from the circles of the
proofs to the official ones that takes the circle through a slot to the circle through the same
dart and a free circle to the component without crossings of the same number. -/
theorem existsUnique_circleEquiv {D : Canon.UnorientedDiagram} (h : D.IsPlanar)
    {B : Finset (Fin D.numCrossings)} {s : Fin D.numCrossings → Bool}
    (hs : ∀ c, c ∈ B ↔ s c = true) :
    ∃! e : D.Circle B ≃ (ofUnoriented D h).Circle s,
      (∀ x, e (D.circleThrough B x) = (ofUnoriented D h).dartCircle s x) ∧
        ∀ i, e (.inr i) = (ofUnoriented D h).loopCircle s i := by
  obtain rfl : B = trueSet s := Finset.ext fun c => by simp [hs, trueSet]
  refine ⟨(circleEquivOfUnoriented D h s).symm,
    ⟨circleEquivOfUnoriented_symm_circleThrough D h s, circleEquivOfUnoriented_symm_inr D h s⟩,
    fun e he => Equiv.ext fun C => ?_⟩
  obtain ⟨x | i, rfl⟩ := D.circleOf_surjective (trueSet s) C
  · exact (he.1 x).trans (circleEquivOfUnoriented_symm_circleThrough D h s x).symm
  · exact (he.2 i).trans (circleEquivOfUnoriented_symm_inr D h s i).symm

end Published2.Links.Diagram
