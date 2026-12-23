/-
Problems in other coordinates of the parameters and of the conditions.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange.Core

/-!
# Other coordinates

If other coordinates are used for the parameters and the conditions of a problem, its solutions stay
the same.  Their number changes by the signs of the isomorphisms.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.change P e f`: the problem in other coordinates.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsRegularTo.of_change`: regular problems.
* `FurtherProofs.InstantonKnot.Problem.number_change`,
  `FurtherProofs.InstantonKnot.Family.Signs.IsInvariant.number_change`: the numbers of solutions.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  (P : Problem 𝒯 Λ Φ) (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ')

variable {P} {z : Λ' × (M → V)}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

variable {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}

end Problem

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {P : Family F Λ} {S : Set (M → FormSpace)} (o : P.Signs S) (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ')
  {C : Λ → (M → FormSpace) → Φ}

/-- The orientations of a family in other coordinates of the parameters. -/
def Signs.change : (P.comp e.contDiff).Signs S := Problem.Signs.change e (.refl ℝ Unit) o

variable [BoundarylessManifold I M] [T2Space M] {o}

/-- Gauge transformations keep the signs also in other coordinates. -/
theorem Signs.IsInvariant.change (ho : o.IsInvariant) : (o.change e).IsInvariant := by
  intro g z z' hz hz' p q L hL hi
  have h1 : corner L = (P.problem fun _ _ => ()).fieldOperator (e z.1.1, z.1.2) :=
    hL.trans (Problem.fieldOperator_change (P := P.problem fun _ _ => ()) e (.refl ℝ Unit))
  have h2 : (e z'.1.1, z'.1.2) = (e z.1.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.1.2) :=
    congrArg (fun z : Λ' × (M → FormSpace) => (e z.1, z.2)) hz'
  exact ho g ⟨(e z.1.1, z.1.2), z.2⟩ ⟨(e z'.1.1, z'.1.2), z'.2⟩ hz h2 h1 hi

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ]
  [FiniteDimensional ℝ Φ']

/-- **The number of solutions of a family in other coordinates.** -/
theorem Signs.IsInvariant.number_change (ho : o.IsInvariant) (hC : F.theory.IsCondition C)
    (U : Set Λ) :
    ((P.comp e.contDiff).problem fun l A => f (C (e l) A)).number {z | z.2 ∈ S ∧ e z.1 ∈ U}
      (o.change e).sgn = basisSign e * basisSign f *
        (P.problem C).number {z | z.2 ∈ S ∧ z.1 ∈ U} o.sgn := by
  refine Problem.number_change (P := P.problem C) e f (K := {z | z.2 ∈ S ∧ z.1 ∈ U})
    (fun z hz w hw => ho.sgn_eq hC hz.1.isField hw.1.isField hz.2.1 hw.2.1) fun z hz L hL hi => ?_
  exact Problem.Signs.sgn_change e (.refl ℝ Unit) o f hz.2.1
    (fst_comp_eq_fieldOperator hL hz.1.isField) hi

end Family

end FurtherProofs.InstantonKnot
