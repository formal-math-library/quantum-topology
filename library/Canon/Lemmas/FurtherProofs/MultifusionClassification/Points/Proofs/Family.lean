import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Source
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Equivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Proofs.Cones

/-!
# Multifusion 2-categories with identified centres as families

## Main results

* `areEquivalent_family`: multifusion 2-categories whose Müger centre is identified with the target
  of a faithful dominant functor `E ⥤ F` are families over every free model of the fibre functors of
  `E`.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E F : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]
  [Category.{u} F] [Preadditive F] [Linear k F] [MonoidalCategory F] [SymmetricCategory F]
  [IsMultifusion k F] {π : E ⥤ F} [π.Braided] [π.Additive] [π.Linear k]

/-- **Multifusion 2-categories with identified centres** are families over a free model of the fibre
functors. -/
theorem areEquivalent_family (hπ : π.Faithful) (hπ' : IsDominant π) (P : FreeModel k E) :
    AreEquivalent (nerve (Identified (k := k) π)) (nerve (Family π P)) :=
  areEquivalent_of_cones hπ hπ' (isWeakEquivalence_sourceFunctor P)
    (isWeakEquivalence_targetFunctor P)

end FurtherProofs.MultifusionClassification
