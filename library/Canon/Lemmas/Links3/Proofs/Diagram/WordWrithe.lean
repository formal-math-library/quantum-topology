import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlicedPlanarity
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordWrithe
import Canon.Topology.Knot.Braid

/-!
# The writhe of a word of slices and of a braid word

`Canon.SlicedTangle.wordWrithe` is the sum of the signs of the crossings in a word of slices, in
which the strands may have any directions and turn back. `GeometricBraid.wordWrithe` is the writhe
of a braid word. A braid word drawn on strands that all have one direction is a word of slices with
the same writhe. For closed words of slices, which need not come from braids, the first notion is
the official writhe `Diagram.PD.writhe` of the diagram that they draw.

## Main results

* `Published3.Links.WordWrithe.wordWrithe_braidSlices`
* `Published3.Links.WordWrithe.wordWrithe_slices`
-/

open Canon Canon.SlicedTangle

universe u v

namespace Published3.Links.WordWrithe

variable {κ : Type u}

/-- A crossing drawn on parallel strands has the sign of its letter. -/
private theorem wordWrithe_crossingAt (d : Bool) : ∀ (s : List (TangleEnd κ)) (i : ℕ) (o : Bool),
    (∀ a ∈ s, a.2 = d) → i + 1 < s.length →
      wordWrithe (crossingAt s i o) = if o then 1 else -1
  | [], i, o, _, h => by simp at h
  | [_], i, o, _, h => by simp at h
  | a :: b :: r, 0, o, hs, _ => by
    simp [crossingAt, wordWrithe, Slice.crossingSign, crossingIsPositive, hs a, hs b]
  | a :: b :: r, i + 1, o, hs, h => by
    rw [crossingAt, wordWrithe_whisker]
    exact wordWrithe_crossingAt d (b :: r) i o (fun c hc => hs c (by simp_all)) (by simpa using h)

/-- Exchanging two neighbours keeps the members of a list. -/
private theorem mem_of_mem_swapAt {α : Type*} {c : α} : ∀ {s : List α} {i : ℕ},
    c ∈ swapAt s i → c ∈ s
  | [], i => by cases i <;> simp [swapAt]
  | [_], 0 => by simp [swapAt]
  | a :: b :: r, 0 => by simp only [swapAt, List.mem_cons]; tauto
  | a :: r, i + 1 => by
    simp only [swapAt, List.mem_cons]
    exact Or.imp_right mem_of_mem_swapAt

/-- **Braid words.** A braid word drawn on parallel strands, all upwards or all downwards, has the
writhe of the braid word. -/
theorem wordWrithe_braidSlices {n : ℕ} {s : List (TangleEnd κ)} (hn : s.length = n) {d : Bool}
    (hs : ∀ a ∈ s, a.2 = d) (w : BraidWord n) :
    SlicedTangle.wordWrithe (braidSlices s w) = GeometricBraid.wordWrithe w := by
  have he : ∀ w : BraidWord n, ∀ a ∈ braidEnds s w, a.2 = d := fun w => by
    induction w with
    | nil => exact hs
    | cons l w ih => exact fun a ha => ih a (mem_of_mem_swapAt ha)
  induction w with
  | nil => rfl
  | cons l w ih =>
    have hl : (l.1 : ℕ) + 1 < (braidEnds s w).length := by
      have := l.1.2
      rw [length_braidEnds, hn]
      omega
    rw [braidSlices, wordWrithe_append, ih, wordWrithe_crossingAt d _ _ _ (he w) hl, add_comm]
    rfl

/-- **Closed words.** A closed word of slices has the writhe of the link diagram that it draws. -/
theorem wordWrithe_slices (d : SlicedTangle κ (NoCoupon κ) [] []) :
    wordWrithe d.slices =
      (Diagram.PD.ofUnoriented d.linkDiagram.toUnorientedDiagram d.isPlanar_linkDiagram).writhe
        (Diagram.PD.ofLinkOrientation d.linkDiagram d.isPlanar_linkDiagram) :=
  d.writhe_linkDiagram.symm.trans
    (Finset.sum_congr rfl fun c _ => (Diagram.PD.sign_ofLinkOrientation _ _ c).symm)

end Published3.Links.WordWrithe
