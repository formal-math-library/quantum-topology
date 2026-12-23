/-
Pairs of a section and a one-form, cut down to the domains of the charts.
-/
import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Pairs of forms on the charts

The operators that orient the connections of an admissible bundle take pairs of a section and a
one-form, and cut them down to the domains of the charts.

## Main results

* `FurtherProofs.InstantonKnot.Official.isLinearMap_restrictPair`: the restriction is linear.
* `FurtherProofs.InstantonKnot.Official.restrictPair_eq_self`: it keeps pairs of forms.
* `FurtherProofs.InstantonKnot.Official.restrictPair_pairI`: it commutes with the complex structure
  of a field.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open InstantonWeb.FlatModel (smul_zero_end)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {P : BifoldBundle A}

/-- The restriction to the charts is linear. -/
theorem isLinearMap_restrictPair : IsLinearMap ℝ (restrictPair (A := A)) where
  map_add u v := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i <;> simp [restrictPair, hx]
  map_smul c u := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i <;> simp [restrictPair, hx, smul_zero_end]

/-- The restriction to the charts in terms of indicators. -/
theorem restrictPair_eq_indicator (u : FramePair A) : restrictPair u =
    (fun i => (A.domain i).indicator (u.1 i), fun i => (A.domain i).indicator (u.2 i)) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  by_cases hx : x ∈ A.domain i <;> simp [restrictPair, hx]

/-- Pairs of forms vanish outside the charts. -/
theorem restrictPair_eq_self {u : FramePair A} (hu : u ∈ pairForms P) : restrictPair u = u := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  by_cases hx : x ∈ A.domain i <;> simp [restrictPair, hx, hu.1.2.1 i x, hu.2.2.1 i x]

/-- The complex structure is defined at each point. -/
theorem restrictPair_pairI (ξ : UnitField g) (u : FramePair A) :
    restrictPair (ξ.pairI u) = ξ.pairI (restrictPair u) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  by_cases hx : x ∈ A.domain i <;>
  simp [restrictPair, UnitField.pairI, starTwo, hx, smul_zero_end]

end FurtherProofs.InstantonKnot.Official
