/-
The closure of a clasp and the official Hopf link.
-/
import Canon.Lemmas.Links2.Proofs.PureBraid.ClosureLink
import Canon.Lemmas.Links2.Proofs.StandardDiagram.HopfLink
import Canon.Other.Proofs.Lemmas.FiniteType.LinkLinking

/-!
# The closure of a clasp

The proofs on pure braids close the clasp `σ₁²` by two parallel return paths. The link that they
obtain is the mirror image of the official Hopf link.

## Main results

* `Published2.Links.PureBraidClosure.linkEquiv_claspLink_isotopicB`: the comparison.
-/

noncomputable section

open scoped Manifold

namespace Published2.Links.PureBraidClosure

open Canon.PureBraidClosure ProperLinkLinking

/-- **The closure of a clasp** is isotopic to the mirror image of the official Hopf link. -/
theorem linkEquiv_claspLink_isotopicB : (linkEquiv claspLink).IsotopicB Knot.hopfLink.mirror := by
  have h₁ : (linkEquiv claspLink).reverse.IsotopicB Aarhus.hopfLink :=
    (isLabelledClosure_iff Canon.BraidWord.PureLoop.toPerm_clasp _).1
      ⟨_, Aarhus.isClosedBraidFrom_hopfLink, .refl _⟩
  have h₂ := (h₁.trans HopfLink.hopfLink_isotopicB_mirror).reverse
  rw [Knot.Link.reverse_reverse] at h₂
  exact h₂.trans Knot.hopfLink_isotopic_reverse.mirror.symm

end Published2.Links.PureBraidClosure

end
