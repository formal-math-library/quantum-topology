import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.IteratedSpans.Complete
import Canon.Lemmas.HigherCat.IteratedSpans.Globular
import Canon.Lemmas.HigherCat.IteratedSpans.Labels
import Canon.Lemmas.HigherCat.IteratedSpans.Segal

/-!
# Iterated spans form a symmetric monoidal (∞, n)-category

The iterated spans of diagrams of spaces satisfy the Segal conditions in every direction, are
globular and complete, and the values at several labels are the products of those at one label.

## Main results

* `HigherCat.isSymmetricMonoidalComplete_spans`
-/

open CategoryTheory Supplements

namespace HigherCat

variable {n : ℕ} {R : Type} [SmallCategory R] (S : Set R)

/-- **Iterated spans form a symmetric monoidal (∞, n)-category.** -/
theorem isSymmetricMonoidalComplete_spans : IsSymmetricMonoidalComplete (spans n S) :=
  have h (m) : IsNFoldSegal ((spans n S).obj m) :=
    ⟨isSegalSpace_slice_spans S m, isEssentiallyConstant_spans S m⟩
  ⟨⟨h, isWeakEquivalence_lift_segalMorphism_spans S⟩, fun m =>
    ⟨h m, fun _ => kanComplex_kanReplacement_obj _, fun i _ =>
      ⟨isSegalSpace_slice_spans S m i _, isWeakEquivalence_toInvSpace_spans S m i _⟩⟩⟩

end HigherCat
