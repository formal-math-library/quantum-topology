import Canon.Lemmas.FurtherTheory.AugmentationSlice.Homogeneous
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilSubstitution
import Canon.Lemmas.KnotContact.TrefoilAugmentation

/-!
# The polynomial of the augmentations of the trefoil

`Homfly.SymColour.trefoilCordPoly` is what remains when the two cords are eliminated from the
equations of an augmentation for the cube of the generator on two strands, at `U = 1`.  It is the
augmentation polynomial of the slice `U = 1` in the sense of
`KnotContact.IsSlicedAugmentationPolynomial`, which determines it up to sign.

## Main result

* `Published2.Links.KnotContact.isSlicedAugmentationPolynomial_trefoilWord_iff`
-/

namespace Published2.Links.KnotContact

open MvPolynomial _root_.KnotContact Homfly.SymColour

/-- The augmentation polynomials of the trefoil in the three variables `λ`, `μ`, `V` of the slice
`U = 1` are the polynomial `trefoilCordPoly` and its negative. -/
theorem isSlicedAugmentationPolynomial_trefoilWord_iff (A : MvPolynomial (Fin 3) ℤ) :
    IsSlicedAugmentationPolynomial 2 trefoilWord A ↔
      A = trefoilCordPoly (X 0) (X 1) (X 2) ∨ A = -trefoilCordPoly (X 0) (X 1) (X 2) := by
  have h := FurtherTheory.isSlicedAugmentationPolynomial_atU isAugmentationPolynomial_trefoilWord
  have he : FurtherTheory.atU (trefoilPoly ℤ) = -trefoilCordPoly (X 0) (X 1) (X 2) := by
    rw [FurtherTheory.atU, aeval_trefoilPoly, trefoilCordPoly]
    simp
    ring
  rw [he] at h
  constructor
  · intro hA
    rcases PlaneLocus.eq_or_eq_neg_of_zeroLocus_eq h.2.1 hA.2.1 h.2.2.1 hA.2.2.1
      (h.2.2.2.2.trans hA.2.2.2.2.symm) with hA | hA
    · exact Or.inr hA
    · exact Or.inl (hA.trans (neg_neg _))
  · rintro (rfl | rfl)
    · obtain ⟨hw, hd, hs, hX, hz⟩ := h
      refine ⟨hw, fun d h => hd d (dvd_neg.2 h), hs.squarefree_of_dvd ?_,
        fun i h => hX i (dvd_neg.2 h), ?_⟩
      · rw [map_neg, dvd_neg]
      · rwa [map_neg, Ideal.span_singleton_neg] at hz
    · exact h

end Published2.Links.KnotContact
