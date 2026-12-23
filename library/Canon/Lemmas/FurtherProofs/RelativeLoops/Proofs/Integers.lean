import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.HigherFusion.Condensation.SigmaSpace
import Canon.Lemmas.FurtherProofs.RelativeLoops.Total
import Canon.Lemmas.FurtherProofs.WittPowers.Basic
import Canon.Lemmas.FurtherProofs.WittPowers.Family
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Disjoint unions of contractible Kan complexes over the tuples of integers

The disjoint unions of contractible Kan complexes over the tuples of integers are Kan complexes,
weakly equivalent to the sets of tuples.

## Main results

* `FurtherProofs.RelativeLoops.kanComplex_total`
* `FurtherProofs.RelativeLoops.isWeakEquivalence_totalMark`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat WittPowers HigherFusion

variable (P : integerTuples.Elements ⥤ SSet.{0}) (hP : ∀ a k, Fills (P.obj a) k)

/-- The map from the disjoint union to the set of tuples. -/
private def label (m : SegalGamma) : (total P).obj m ⟶ discrete.obj (integerTuples.obj m) :=
  sigmaSpace.label _

include hP

/-- **The disjoint unions are Kan complexes.** -/
theorem kanComplex_total (m : SegalGamma) : SSet.KanComplex ((total P).obj m) :=
  have (a : integerTuples.obj m) : SSet.KanComplex (P.obj ⟨m, a⟩) :=
    SSet.kanComplex_of_trivialFibrations_toUnit
      ((SSet.trivialFibrations_toUnit_iff_boundary _).2 fun k => hP _ k)
  inferInstanceAs (SSet.KanComplex (sigmaSpace fun a : integerTuples.obj m => P.obj ⟨m, a⟩))

private theorem isWeakEquivalence_label (m : SegalGamma) : IsWeakEquivalence (label P m) := by
  have h1 (a : integerTuples.obj m) : IsWeakEquivalence (toUnit (P.obj ⟨m, a⟩)) :=
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (SSet.isWeakEquivalence_of_trivialFibrations
      ((SSet.trivialFibrations_toUnit_iff_boundary _).2 fun k => hP _ k))
  have h2 : IsIso (sigmaSpace.label fun _ : integerTuples.obj m => 𝟙_ SSet.{0}) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine ⟨fun x y h => ?_, fun a => ⟨⟨a, PUnit.unit⟩, rfl⟩⟩
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    obtain rfl : a = b := h
    rfl
  exact (sigmaSpace.isWeakEquivalence_map h1).comp
    (isWeakEquivalence_of_isIso (sigmaSpace.label fun _ : integerTuples.obj m => 𝟙_ SSet.{0}))

/-- **The map to the discrete set of summands is a weak equivalence.** -/
theorem isWeakEquivalence_totalMark (m : SegalGamma) :
    IsWeakEquivalence ((total.mark P).app m) :=
  isWeakEquivalence_label P hP m

end FurtherProofs.RelativeLoops
