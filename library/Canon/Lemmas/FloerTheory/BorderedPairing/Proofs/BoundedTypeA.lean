/-
Bounded type A representatives in bordered Floer homology.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.GenericEnds
import Canon.Lemmas.BorderedFloer.Boundedness.Modules
import Canon.Lemmas.BorderedFloer.BoxTensor.Representatives
import Canon.Lemmas.BorderedFloer.CountModule.EndsFromModuli
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Existence

/-!
# Bounded type A modules

Every bordered manifold has an admissible diagram; for generic structures on it the counts of
curves form a bounded type A module.  This is the first clause of the pairing theorem, and under
invariance it gives a bounded representative.

## Main results

* `FloerTheory.BorderedPairing.holdsForGenericStructure_exists_typeA`: the modules exist on a
  provincially admissible diagram.
* `FloerTheory.BorderedPairing.exists_isTypeAModule_isBounded`: bounded modules of admissible
  diagrams.
* `FloerTheory.BorderedPairing.exists_isTypeARepresentative_isBounded`: bounded representatives.
-/

open scoped Manifold ContDiff
open BorderedFloer

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- An admissible diagram is provincially admissible. -/
theorem isProvinciallyAdmissible_of_isAdmissible {H : AnalyticBorderedDiagram Z}
    (h : H.IsAdmissible) : H.IsProvinciallyAdmissible :=
  fun n hn _ => h n hn

/-- For generic structures on a provincially admissible diagram the counts form a type A
module. -/
theorem holdsForGenericStructure_exists_typeA (H : AnalyticBorderedDiagram Z)
    (hH : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J : H.StructureFamily =>
      ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M :=
  holdsForGenericStructure_isTypeAModule hH (Strips.finite_images_and_even_ends H hH)

/-- Every bordered manifold has an admissible diagram whose generic type A modules exist and are
bounded. -/
theorem exists_isTypeAModule_isBounded (h : IsBorderedManifold Z o φ) :
    ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsAdmissible ∧
      H.HoldsForGenericStructure fun J : H.StructureFamily =>
        ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M ∧ M.IsBounded := by
  obtain ⟨H, hr, ha⟩ := h.exists_isAdmissible_represents
  exact ⟨H, hr, ha, Boundedness.holdsForGenericStructure_bounded_typeA ha
    (holdsForGenericStructure_exists_typeA H (isProvinciallyAdmissible_of_isAdmissible ha))⟩

/-- When the modules of any two diagrams are equivalent, the manifold has a bounded type A
representative. -/
theorem exists_isTypeARepresentative_isBounded (h : IsBorderedManifold Z o φ)
    (hinv : TypeAInvariant o φ) :
    ∃ M : AInfinityModule (borderedDGA Z), IsTypeARepresentative o φ M ∧ M.IsBounded := by
  obtain ⟨H, hr, ha, hb⟩ := exists_isTypeAModule_isBounded h
  have hp := isProvinciallyAdmissible_of_isAdmissible ha
  obtain ⟨-, -, -, -, J, -, ⟨M, hM, hMb⟩, hJ⟩ := exists_of_holdsForGenericStructure H
    (holdsForGenericStructure_and H hb (hinv H H hr hp hr hp))
  refine ⟨M, ⟨H, hr, hp, fun V h₁ h₂ h₃ => ?_⟩, hMb⟩
  obtain ⟨G, hG, hGd, hP⟩ := holdsForGenericStructure_and H hb hJ V h₁ h₂ h₃
  exact ⟨G, hG, hGd, fun J' hJ' =>
    let ⟨⟨M', hM', _⟩, e⟩ := hP J' hJ'
    ⟨M', hM', e M M' hM hM'⟩⟩

end FloerTheory.BorderedPairing
