/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.CompletionUniversal

/-!
# Presentations of the free ribbon category

An extension to rotated pictures presents the ribbon category free on its object `a` when its
completion is free on the image of `a`.  By the universal property of completions this means that
the ribbon functors from the extension itself to a ribbon category are determined by their values at
`a`, and that these are arbitrary.

## Main results

* `HigherFusion.RotatedPictureExtension.isFreeOn_iff_forall_isWeakEquivalence`: presentations of the
  free ribbon category by their functors.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

namespace HigherFusion.RotatedPictureExtension

/-- **Presentations of the free ribbon category**: an extension `C` to rotated pictures presents the
ribbon category free on the object `a` exactly when, for every ribbon category `E`, evaluation at
`a` is a weak equivalence from the ribbon functors from `C` to `E` to the objects of `E`. -/
theorem isFreeOn_iff_forall_isWeakEquivalence {C : RotatedPictureExtension}
    (a : C.objects _⦋0⦌) : C.IsFreeOn a ↔
      ∀ E : RibbonCategory, IsWeakEquivalence (C.evalFunctors E.toRotatedPictureExtension a) := by
  have key : ∀ {D : RibbonCategory} (η : C.G ⟶ D.G) (E : RibbonCategory),
      coherentNat.precomp η E.G ≫ C.evalFunctors E.toRotatedPictureExtension a =
        D.evalFunctors E.toRotatedPictureExtension ((η.app _).app (op ⦋0⦌) a) :=
    fun η _ => coherentNat.precomp_evalAt η _ a
  refine ⟨fun ⟨D, η, hη, hD⟩ E => .of_comp_left (hη.isWeakEquivalence_precomp E) ?_, fun h => ?_⟩
  · exact key η E ▸ hD E
  · obtain ⟨D, η, hη⟩ := exists_isRibbonCompletion C
    exact ⟨D, η, hη, fun E => key η E ▸ (hη.isWeakEquivalence_precomp E).comp (h E)⟩

end HigherFusion.RotatedPictureExtension
