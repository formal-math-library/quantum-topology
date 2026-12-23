/-
Signed numbers of solutions on orbifolds with the signs of the linearised equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Signs and dimensions over orbifolds

## Main definitions

* `FurtherProofs.Orbifold.Problem.HasDimension z d`: the dimension at a solution.
* `FurtherProofs.Orbifold.Problem.linearization z`: the linearised problem.
* `FurtherProofs.Orbifold.Problem.number K sgn`: the number of solutions in `K`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}
  [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (P : Problem 𝒯 Λ Φ)

/-- The index of the linearised problem at `z` is `d`. -/
def HasDimension (z : Λ × (M → V)) (d : ℤ) : Prop :=
  ∃ L, P.IsLinearization z L ∧ L.IsFredholm ∧ L.toLinearMap.index = d

open Classical in
/-- The linearised problem at `z`, and zero if there is none. -/
def linearization (z : Λ × (M → V)) : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ :=
  if h : ∃ L, P.IsLinearization z L then h.choose else 0

variable {P} in
theorem IsLinearization.linearization_eq {z : Λ × (M → V)}
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (h : P.IsLinearization z L) :
    P.linearization z = L := by
  have h' : ∃ L, P.IsLinearization z L := ⟨L, h⟩
  rw [linearization, dif_pos h']
  exact h'.choose_spec.eq h

/-- **The number of solutions in `K`**, each with the sign `sgn` of the linearised problem. -/
def number (K : Set (Λ × (M → V)))
    (sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ) : ℤ :=
  P.count K fun z => sgn z (P.linearization z)

end FurtherProofs.Orbifold.Problem
