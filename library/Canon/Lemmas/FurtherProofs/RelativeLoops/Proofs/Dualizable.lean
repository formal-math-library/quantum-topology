import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Objects
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Main

/-!
# The relative loops are fully dualizable

Let `D` be a symmetric monoidal complete fold Segal space with adjoints for its morphisms of every
dimension.  The relative loops of a map of tuples of integers to its objects are fully dualizable.

## Main results

* `FurtherProofs.RelativeLoops.isFullyDualizableCategory_relativeLoops`
-/

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace WittPowers

variable {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}
  (hD : IsSymmetricMonoidalComplete D) (hA : HasAdjoints (D.obj (1 : ℕ)))
  {Q : SegalGamma ⥤ SSet.{0}} (kQ : ∀ m, SSet.KanComplex (Q.obj m))
  (μ : Q ⟶ integerTuples ⋙ discrete) (hμ : ∀ m, IsWeakEquivalence (μ.app m))
  (φ : Q ⟶ coreGamma D)

include hD hA kQ μ hμ in
/-- **The relative loops are fully dualizable.** -/
theorem isFullyDualizableCategory_relativeLoops : IsFullyDualizableCategory (relativeLoops φ) :=
  (HigherFusion.isFullyDualizableCategory_iff_complete_and_hasDuals _ n.succ_pos).2
    ⟨isSymmetricMonoidalComplete_arrowsGamma hD (kanComplex_pairs kQ)
      (isWeakEquivalence_segal_tensor kQ
        (isWeakEquivalence_segal_of_mark kQ μ hμ bijective_integerTuples)) _ _,
    admitsAdjoints_one_deloopingSpace_relativeLoops hD (hA 1 Nat.one_pos (by omega)) kQ μ hμ φ,
    hasAdjoints_arrowsOver (X := D.obj (1 : ℕ)) (hD.2 _) hA _ _⟩

end FurtherProofs.RelativeLoops
