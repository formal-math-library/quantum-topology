import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Main
import Canon.Published2.CylinderTangle

/-!
# Stacks of tangles in the cylinder

The proofs about the relative Kauffman skein module of the cylinder work with two sets: the stack of
two subsets of the cylinder, and the union of the chords through the framed points.  They are the
stacked tangle and the identity tangle of the library.

## Main results

* `Published2.Links.Skein.isStacking_iff`: for framed points that can be stacked, a set is a
  stacking of two tangles exactly when the tangles are straight near their ends and the set is
  their stack.
* `Published2.Links.Skein.straightSet_eq_identity`: the union of the chords through the framed
  points is the identity tangle.
-/

open Set Skein Skein.RelKauffmanCylinder

namespace Published2.Links.Skein

variable {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A set `L` is the tangle `L₁` stacked on the tangle `L₂` exactly when both tangles are straight
near their ends and `L` is the stack of the two sets.  The framed points, the same for both tangles,
are those that can be stacked: they lie on the lateral surface of the cylinder in the plane `x = 0`,
strictly between the lids, and the mirror in the plane `y = 0` exchanges the upper and the lower
ones. -/
theorem isStacking_iff (hξ : IsStackPts ξ) {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))} :
    IsStacking ξ ξ L₁ L₂ L ↔ (∃ d > 0, IsStraightLink ξ d L₁) ∧ (∃ d > 0, IsStraightLink ξ d L₂) ∧
      L = stackSet L₁ L₂ := by
  refine ⟨fun ⟨_, _, _, _, _, _, h₁, h₂, _, h⟩ => ⟨h₁, h₂, h⟩, ?_⟩
  rintro ⟨⟨d₁, hd₁, h₁⟩, ⟨d₂, hd₂, h₂⟩, rfl⟩
  exact isStacking_of_isStraightLink hξ hd₁ hd₂ h₁ h₂

/-- Whatever the framed points of the two tangles are, the tangle `L₁` stacked on the tangle `L₂` is
the stack of the two sets. -/
theorem eq_stackSet {k' : ℕ} {ξ' : Fin k' → ℝ → EuclideanSpace ℝ (Fin 3)}
    {L₁ L₂ L : Set (EuclideanSpace ℝ (Fin 3))} (h : IsStacking ξ ξ' L₁ L₂ L) :
    L = stackSet L₁ L₂ :=
  h.2.2.2.2.2.2.2.2.2

/-- The union of the chords through the framed points is the identity tangle over them, for all
framed points. -/
theorem straightSet_eq_identity (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) :
    straightSet ξ = CylinderTangle.identity ξ := by
  have key : ∀ (q : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      AffineMap.lineMap q !₂[q 0, -q 1, q 2] s = chordPoint (2 * s) q := by
    intro q s
    ext j
    fin_cases j <;> (simp [AffineMap.lineMap_apply, chordPoint]; try ring)
  ext p
  simp only [straightSet, CylinderTangle.identity, mem_iUnion, mem_ofPred_eq,
    segment_eq_image_lineMap, mem_image, exists_prop, key]
  constructor
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    exact ⟨i, t, ht, s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring_nf⟩
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    exact ⟨i, t, ht, 2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

end Published2.Links.Skein
