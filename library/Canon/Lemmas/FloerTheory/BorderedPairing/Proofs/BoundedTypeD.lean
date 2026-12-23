/-
Bounded type D representatives in bordered Floer homology.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.Modules
import Canon.Lemmas.BorderedFloer.BoxTensor.Representatives
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Existence
import Canon.Lemmas.FloerTheory.BorderedTwist.Generic

/-!
# Bounded type D structures

From the existence of type A modules on provincially admissible diagrams: every bordered manifold
has an admissible diagram with bounded type D structures, the second clause of the pairing
theorem, and under invariance a bounded representative.

## Main results

* `FloerTheory.BorderedPairing.exists_isTypeDStructure_isBounded`: bounded structures of admissible
  diagrams.
* `FloerTheory.BorderedPairing.exists_isTypeDRepresentative_isBounded`: bounded representatives.
-/

open scoped Manifold ContDiff
open BorderedFloer

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- If provincially admissible diagrams have type A modules, every bordered manifold has an
admissible diagram whose generic type D structures exist and are bounded. -/
theorem exists_isTypeDStructure_isBounded
    (hA : ∀ H : AnalyticBorderedDiagram Z, H.IsProvinciallyAdmissible →
      H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M)
    (h : IsBorderedManifold Z o φ) :
    ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsAdmissible ∧
      H.HoldsForGenericStructure fun J : H.StructureFamily =>
        ∃ N : TypeDStructure (borderedDGA Z.reverse), H.IsTypeDStructure J N ∧ N.IsBounded := by
  obtain ⟨H, hr, ha⟩ := h.exists_isAdmissible_represents
  exact ⟨H, hr, ha, Boundedness.holdsForGenericStructure_bounded_typeD ha
    (BorderedTwist.exists_typeD_of_generic (hA H fun n hn _ => ha n hn))⟩

/-- When also the structures of any two diagrams are equivalent, the manifold has a bounded type
D representative. -/
theorem exists_isTypeDRepresentative_isBounded
    (hA : ∀ H : AnalyticBorderedDiagram Z, H.IsProvinciallyAdmissible →
      H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M)
    (h : IsBorderedManifold Z o φ) (hinv : TypeDInvariant o φ) :
    ∃ N : TypeDStructure (borderedDGA Z.reverse), IsTypeDRepresentative o φ N ∧ N.IsBounded := by
  obtain ⟨H, hr, ha, hb⟩ := exists_isTypeDStructure_isBounded hA h
  have hp : H.IsProvinciallyAdmissible := fun n hn _ => ha n hn
  obtain ⟨-, -, -, -, J, -, ⟨N, hN, hNb⟩, hJ⟩ := exists_of_holdsForGenericStructure H
    (holdsForGenericStructure_and H hb (hinv H H hr hp hr hp))
  refine ⟨N, ⟨H, hr, hp, fun V h₁ h₂ h₃ => ?_⟩, hNb⟩
  obtain ⟨G, hG, hGd, hP⟩ := holdsForGenericStructure_and H hb hJ V h₁ h₂ h₃
  exact ⟨G, hG, hGd, fun J' hJ' =>
    let ⟨⟨N', hN', _⟩, e⟩ := hP J' hJ'
    ⟨N', hN', e N N' hN hN'⟩⟩

end FloerTheory.BorderedPairing
