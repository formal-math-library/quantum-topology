/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.ConjugationTwisting.RepresentationClass

/-!
# The class of a representation at the identity element

An isomorphism over the multiplication trivialises a twisting of a compact group at the identity
element, and so gives a representation of the group a class in the twisted group there.

## Main definitions

* `KTheory.ConjugationTwisting.IsFibreClass`: the class at the identity element.
-/

noncomputable section

namespace KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- The class `c` at the identity element is that of the representation `V` for the trivialisation
of the twisting there that the isomorphism `μ` over the multiplication gives: the unitary
representation `π` that moves a frame `p` as the group does and respects the product of `H` that `μ`
gives at `p`. -/
def IsFibreClass [CompactSpace G] (μ : MultiplicationIso τ) {k : ℕ}
    (V : G →* Matrix (Fin k) (Fin k) ℂ) (c : (fibreTwisting τ).twistedK) : Prop :=
  ∃ (p : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))) (π : G →* unitary (H →L[ℂ] H))
    (w : unitary (H →L[ℂ] H))
    (W : (fibreTwisting τ).FrameExtension p →* Matrix (Fin k) (Fin k) ℂ),
    (∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) ∧
    (∀ g, g • p = (fibreTwisting τ).act p (π g)) ∧
    μ.frame p.1.2 p.1.2 = τ.act p.1.2 w ∧
    (∀ g, (π g : H →L[ℂ] H) * w = w * (μ.left (π g) * μ.right (π g))) ∧
    (∀ z, (fibreTwisting τ).frameUnitary p z = π ((fibreTwisting τ).frameHom p z) →
      W z = V ((fibreTwisting τ).frameHom p z)) ∧
    (fibreTwisting τ).IsRepresentationClass p W c

end KTheory.ConjugationTwisting

end
