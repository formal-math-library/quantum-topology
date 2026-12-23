/-
Numbers of solutions of families of equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FamilyNumber.Core

/-!
# Numbers of solutions as sums

The signs of the solutions of a family of equations are invariant under gauge transformations, if
the orientation is.  So the number of solutions is the sum of the signs of representatives.

## Main results

* `FurtherProofs.InstantonKnot.Family.number_eq_sum`: the number as a sum.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open MeasureTheory Set Filter Manifold Module Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Family F Λ} {S : Set (M → FormSpace)} {c : Λ → (M → FormSpace) → Φ}
  {l : Λ} {A B : M → FormSpace}

/-- Transforms of solutions are solutions. -/
theorem Family.isSolution_of_isGaugeEquivalent (hc : F.theory.IsCondition c)
    (h : (P.problem c).IsSolution (l, A)) (hB : F.theory.IsField B)
    (hAB : F.IsGaugeEquivalent A B) : (P.problem c).IsSolution (l, B) :=
  have := (P.isGaugeInvariant_problem hc).isInvariant (K := univ) fun _ _ _ _ => mem_univ _
  (Problem.IsInvariant.mem_solutions (K := univ) ⟨h, mem_univ _⟩ hB hAB).1

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]

/-- **The number of solutions** as a sum over representatives. -/
theorem Family.number_eq_sum (hc : F.theory.IsCondition c) {o : P.Signs S} (ho : o.IsInvariant)
    {U : Set Λ} {R : Finset (Λ × (M → FormSpace))}
    (hR : ∀ z ∈ R, z ∈ (P.problem c).solutions {z | z.2 ∈ S ∧ z.1 ∈ U} ∧ (P.problem c).IsRegular z)
    (hR' : ∀ z ∈ (P.problem c).solutions {z | z.2 ∈ S ∧ z.1 ∈ U}, (P.problem c).IsRegular z →
      ∃! r, r ∈ R ∧ r.1 = z.1 ∧ F.theory.IsGaugeEquivalent r.2 z.2) :
    (P.problem c).number {z | z.2 ∈ S ∧ z.1 ∈ U} o.sgn =
      ∑ r ∈ R, o.sgn r ((P.problem c).linearization r) := by
  exact (P.problem c).count_eq_sum (fun z hz w hw h h' hr => ho.sgn_eq hc hz.1.isField hw.1.isField
    hz.2.1 hw.2.1 h h' hr) hR hR'

end One

end FurtherProofs.InstantonKnot
