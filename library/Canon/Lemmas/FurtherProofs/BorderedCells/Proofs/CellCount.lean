/-
A cell carries one curve.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.CellCount
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.Proofs.Reparametrisation

/-!
# A cell carries one curve

Over a positive domain that is a cell there is, up to translation, exactly one curve, for every path
of structures that is split near the puncture.

## Main results

* `FurtherProofs.BorderedCells.exists_moduliSpace_eq_singleton`: the curve.
* `FurtherProofs.BorderedCells.holdsForGenericStructure_moduliSpace_eq_singleton`: the same for
  generic structures.
-/

open Set HeegaardFloer BorderedFloer FloerTheory.BorderedNice
open scoped Manifold ContDiff

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **A cell carries exactly one curve** up to translation. -/
theorem exists_moduliSpace_eq_singleton {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (C : Cell H x y ρs n)
    (hn : Boundedness.IsPositiveDomain H x y n) {J : H.StructureFamily} {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ O, H.imageModuliSpace J x y n ρs = {O} := by
  obtain ⟨C', hΦ, h0⟩ := exists_isDiscParam_corner_zero C hn
  exact exists_moduliSpace_eq_singleton_of_isDiscParam hΦ h0 hn hJ

/-- **A cell carries exactly one curve** for generic structures. -/
theorem holdsForGenericStructure_moduliSpace_eq_singleton (H : AnalyticBorderedDiagram Z) :
    H.HoldsForGenericStructure fun J => ∀ x y n ρs, Cell H x y ρs n →
      Boundedness.IsPositiveDomain H x y n → ∃ O, H.imageModuliSpace J x y n ρs = {O} :=
  fun _ _ _ _ => ⟨univ, IsGδ.univ, dense_univ,
    fun J _ _ _ _ _ C hn => exists_moduliSpace_eq_singleton C hn J.2⟩

end FurtherProofs.BorderedCells
