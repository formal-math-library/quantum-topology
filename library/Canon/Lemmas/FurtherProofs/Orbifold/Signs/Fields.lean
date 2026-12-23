/-
Signs of the solutions of a family of equations of gauge theory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.SolutionSpace

/-!
# Signs of solutions

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.FieldSpace`: pairs of a parameter and a field.
* `FurtherProofs.Orbifold.Problem.fieldOperator z`: the linearised equation in the direction
  of the fields.
* `FurtherProofs.Orbifold.Problem.Signs P K`: orientations of the linearised equations.
* `FurtherProofs.Orbifold.Problem.Signs.sgn`: the signs of linearised problems.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (Orientation)

open PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The pairs of a parameter and a field in `K`, with the distances in `L²` and in `L⁴`. -/
def MetricFrame.FieldSpace (_ : MetricFrame I M 4) (K : Set (Λ × (M → V))) : Type _ := K

instance (K : Set (Λ × (M → V))) : PseudoEMetricSpace (T.FieldSpace K) where
  edist z w := max (edist z.1.1 w.1.1) (T.sectionDist z.1.2 w.1.2)
  edist_self z := by simp [T.sectionDist_self]
  edist_comm z w := by simp only [edist_comm z.1.1, T.sectionDist_comm z.1.2]
  edist_triangle z w v := max_le
    ((edist_triangle _ w.1.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((T.sectionDist_triangle _ w.1.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

namespace Problem

open FurtherProofs.InstantonKnot (Orientation)

variable (P : Problem 𝒯 Λ Φ) (K : Set (Λ × (M → V)))

open Classical in
/-- The linearised equation at the field `z.2` in the direction of the fields. -/
def fieldOperator (z : Λ × (M → V)) : 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume :=
  if 𝒯.IsField z.2 then .fst ℝ _ Φ ∘L P.linearization z ∘L .inr ℝ Λ _ else 0

variable {P} in
theorem IsLinearization.fieldOperator_eq {z : Λ × (M → V)}
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (h : P.IsLinearization z L)
    (hz : 𝒯.IsField z.2) : P.fieldOperator z = .fst ℝ _ Φ ∘L L ∘L .inr ℝ Λ _ := by
  rw [fieldOperator, if_pos hz, h.linearization_eq]

/-- Orientations of the linearised equations at the fields in `K`. -/
abbrev Signs : Type _ := Orientation fun z : T.FieldSpace K => P.fieldOperator z.1

namespace Signs

open FurtherProofs.InstantonKnot (Orientation)

variable {P K} [FiniteDimensional ℝ Λ] {Ψ : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  [FiniteDimensional ℝ Ψ]

open Classical in
/-- The sign of the linearised problem `L` at `z`. -/
def sgn (o : P.Signs K) (z : Λ × (M → V))
    (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ) : ℤ :=
  if h : z ∈ K then o.signOf (⟨z, h⟩ : T.FieldSpace K) L else 0

end Signs

end Problem

end FurtherProofs.Orbifold
