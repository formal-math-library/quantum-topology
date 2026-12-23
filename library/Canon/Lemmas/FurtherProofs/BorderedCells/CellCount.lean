/-
A cell with a holomorphic parametrisation carries one curve.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.FixedPoint
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.SolutionCurve
import Canon.Lemmas.FurtherProofs.BorderedCells.Uniqueness

/-!
# The curve over a parametrised cell

Over a positive domain that is a cell with a holomorphic parametrisation, whose first corner is at
the angle zero, there is up to translation exactly one curve, for every path of structures that is
split near the puncture.

## Main results

* `FurtherProofs.BorderedCells.exists_moduliSpace_eq_singleton_of_isDiscParam`: the curve.
-/

open HeegaardFloer BorderedFloer FloerTheory.BorderedNice
open scoped Manifold

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **A cell with a holomorphic parametrisation carries exactly one curve** up to translation. -/
theorem exists_moduliSpace_eq_singleton_of_isDiscParam {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {C : Cell H x y ρs n}
    (hΦ : C.IsDiscParam C.param) (h0 : C.corner 0 = 0) (hn : Boundedness.IsPositiveDomain H x y n)
    {J : H.StructureFamily} {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ O, H.imageModuliSpace J x y n ρs = {O} := by
  obtain ⟨g, hg, hg0, hg1, hη, heq⟩ := exists_solution hΦ h0 hJ
  exact Set.exists_eq_singleton_iff_nonempty_subsingleton.2
    ⟨nonempty_moduliSpace_of_equation hΦ h0 hn hJ hg hg0 hg1 hη heq,
      subsingleton_moduliSpace hΦ hJ⟩

end FurtherProofs.BorderedCells
