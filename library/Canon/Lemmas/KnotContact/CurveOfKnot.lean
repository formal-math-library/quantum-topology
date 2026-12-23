import Canon.Lemmas.KnotContact.AugmentationCurve
import Canon.Lemmas.KnotContact.MarkovInvariance
import Canon.Lemmas.PLMarkov.Assembly

/-!
# The augmentation polynomial in two variables is an invariant of the knot

The knot DGA is written down from a braid, and so is its augmentation variety. Two braid words
whose closures are the same knot have the same augmentation variety and the same augmentation
polynomials in two variables, by Markov's theorem.
-/

noncomputable section

namespace KnotContact

open Braid Braid.BraidGroup MvPolynomial
open scoped Manifold

variable {n n' k : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- Two braid words whose closures are equivalent links, the first of them a knot, both close to
knots and have the same augmentation variety. -/
theorem augmentationVariety_eq_of_equivalent (hw : IsKnotWord n w) (hn' : 0 < n')
    (hL : IsClosure (mk n (FreeGroup.mk w)) L) (hL' : IsClosure (mk n' (FreeGroup.mk w')) L')
    (h : L.Equivalent L') :
    IsKnotWord n' w' ∧ augmentationVariety n w = augmentationVariety n' w' := by
  have hM := markovEquiv_of_equivalent_closures hw.1 hn' hL hL' h
  refine ⟨⟨hn', (isAugmentablePoint_iff_of_markovEquiv (R := ℂ) hM hw.2 1 1 1 1).1⟩, ?_⟩
  rw [augmentationVariety_eq, augmentationVariety_eq, augmentationSet_eq_of_markovEquiv hM hw]

/-- **The augmentation polynomial in two variables is an invariant of the knot**: two braid words
that close to the same knot have the same augmentation polynomials. -/
theorem isTwoVariableAugmentationPolynomial_iff_of_equivalent (hw : IsKnotWord n w) (hn' : 0 < n')
    (hL : IsClosure (mk n (FreeGroup.mk w)) L) (hL' : IsClosure (mk n' (FreeGroup.mk w')) L')
    (h : L.Equivalent L') (A : MvPolynomial (Fin 2) ℤ) :
    IsTwoVariableAugmentationPolynomial n w A ↔ IsTwoVariableAugmentationPolynomial n' w' A := by
  obtain ⟨hw', hv⟩ := augmentationVariety_eq_of_equivalent hw hn' hL hL' h
  simp only [IsTwoVariableAugmentationPolynomial, hw, hw', hv]

end KnotContact

end
