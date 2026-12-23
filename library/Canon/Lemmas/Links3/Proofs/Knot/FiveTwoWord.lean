import Canon.Lemmas.Links3.Proofs.Knot.FiveTwo
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Representation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Diagram

/-!
# The codes of the knots `5₂` and `6₁`

The proofs on the small twist knots start from a braid word for `5₂` and from an oriented code for
`6₁`.  The knots that the closed word presents, up to direction and mirror image, are the official
knots `5₂`, and the code is the official diagram of the 2-bridge knot with the bands `2` and `4`.

## Main results

* `Published3.Links.FiveTwoWord.isFiveTwo_iff`: the closed braid word.
* `Published3.Links.FiveTwoWord.isIso_twistCode`: the code of `6₁`.
-/

open scoped Manifold

namespace Published3.Links.FiveTwoWord

/-- The code of `5₂` with five crossings represents whatever the closed word represents. -/
private theorem represents_fiveTwo {L : Canon.Link}
    (h : Canon.FiveTwo.word.closureDiagram.Represents L) :
    Canon.LinkDiagram.fiveTwo.Represents L := by
  obtain ⟨K, hK⟩ := Canon.KnotExample.exists_fiveTwo_isProjectionOf
  exact hK.represents.of_isIsotopic
    (Canon.FiveTwo.reidemeisterEquiv_word.isIsotopic_of_represents h hK.represents).symm

/-- **The knots `5₂`.** A knot of space lies in the official class `5₂` exactly when the closure of
the braid word represents it, its reverse or the mirror image of one of them. -/
theorem isFiveTwo_iff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Knot.IsFiveTwo K.toSphere ↔ ∃ L : Canon.Link,
      (L = K.toPeriodOne ∨ L = K.toPeriodOne.reverse ∨ L = K.toPeriodOne.mirror ∨
        L = K.toPeriodOne.reverse.mirror) ∧ Canon.FiveTwo.word.closureDiagram.Represents L := by
  rw [FiveTwo.isFiveTwo_toSphere_iff]
  refine ⟨Canon.FiveTwo.exists_represents_word, ?_⟩
  rintro ⟨L, hL, h⟩
  have hr (M : Canon.Link) : M.reverseComponents (fun _ => false) = M :=
    Canon.Link.mk_congr (fun _ _ => rfl) ..
  have hm {M : Canon.Link} (hM : Canon.LinkDiagram.fiveTwo.Represents M.mirror) :
      Canon.LinkDiagram.fiveTwo.mirror.Represents M := by
    simpa only [Canon.Link.mirror_mirror] using hM.mirror
  have h := represents_fiveTwo h
  rcases hL with rfl | rfl | rfl | rfl
  · exact .inl ⟨_, Canon.fiveTwo_isIso_doubleTwistDiagram, fun _ => false, (hr _).symm ▸ h⟩
  · exact .inl ⟨_, Canon.fiveTwo_isIso_doubleTwistDiagram, fun _ => true, h⟩
  · exact .inr ⟨_, Canon.fiveTwo_mirror_isIso_doubleTwistDiagram, fun _ => false,
      (hr _).symm ▸ hm h⟩
  · exact .inr ⟨_, Canon.fiveTwo_mirror_isIso_doubleTwistDiagram, fun _ => true, hm h⟩

/-- **The code of `6₁`** is the official 2-bridge diagram with the bands `2` and `4`, with a
direction: the two are equal up to a renumbering of the crossings and half turns. -/
theorem isIso_twistCode : (Diagram.twoBridge [2, 4]).toUnoriented.IsIso
    Canon.SixOne.twistCode.toUnorientedDiagram := by
  have h := Knot.isIso_doubleTwistDiagram_toUnoriented 2 (-4)
  rw [Knot.doubleTwistDiagram, neg_neg] at h
  exact h.trans Canon.SixOne.doubleTwistDiagram_isIso_twistCode

end Published3.Links.FiveTwoWord
