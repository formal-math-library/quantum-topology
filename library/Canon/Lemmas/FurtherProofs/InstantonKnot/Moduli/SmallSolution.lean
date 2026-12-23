/-
Solutions near a given one, with gauge fixing for the metric of the parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Slice

/-!
# Small solutions

In a family of metrics the gauge fixing condition near a connection may be that of the metric of the
solution.  Then the equation with the gauge fixing condition is elliptic for one metric.

## Main definition

* `FurtherProofs.InstantonKnot.Family.IsSmallSolution P z x w`: the sum of `z` and of `x` is a
  solution with gauge fixing.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {z : Λ × (M → FormSpace)}
  {x : Λ × F.imaginaryForms.jets} {w : M → ImaginaryForm 4}

/-- The form `w` of class `L²_1` is smooth, and its sum with the connection `z.2` is a solution for
the parameter `z.1 + x.1`, with gauge fixing at `z.2` for the metric of this parameter. -/
structure IsSmallSolution (P : Family F Λ) (z : Λ × (M → FormSpace))
    (x : Λ × F.imaginaryForms.jets) (w : M → ImaginaryForm 4) : Prop where
  isJet : F.imaginaryForms.IsJet x.2.1 w
  isSolution : (P.problem fun _ _ => ()).IsSolution (z.1 + x.1, z.2 + fun y => toForm (w y))
  fixing_eq_zero : F.theory.fixing (P.metric (z.1 + x.1)) z.2 (fun y => toForm (w y)) = 0

theorem IsSmallSolution.isTranslate (h : P.IsSmallSolution z x w) :
    F.theory.IsTranslate z x (z.1 + x.1, z.2 + fun y => toForm (w y)) := ⟨w, h.isJet, rfl⟩

end FurtherProofs.InstantonKnot.Family
