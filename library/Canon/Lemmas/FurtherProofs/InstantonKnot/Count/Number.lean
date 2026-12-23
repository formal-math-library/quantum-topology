/-
Signed numbers of solutions with the signs of the linearised equations, and their dimensions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Signs and dimensions

The sign of a solution belongs to the linearised problem.  The index of the linearised problem is
the dimension of the space of solutions near a solution at which the problem is onto.

## Main definitions

* `FurtherProofs.InstantonKnot.Problem.HasDimension z d`: the dimension at a solution.
* `FurtherProofs.InstantonKnot.Problem.linearization z`: the linearised problem.
* `FurtherProofs.InstantonKnot.Problem.number K sgn`: the number of solutions in `K`.
* `FurtherProofs.InstantonKnot.step`: a smooth step.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth function which is `0` up to the time `-1` and `1 + s` from the time `-1/2` on. -/
def step (s : ℝ) : ℝ := (1 + s) * Real.smoothTransition (2 * (1 + s))

theorem contDiff_step : ContDiff ℝ ∞ step := by
  have h : ContDiff ℝ ∞ fun s : ℝ => 1 + s := by fun_prop
  exact h.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul h))

theorem step_of_le {s : ℝ} (hs : s ≤ -1) : step s = 0 := by
  rw [step, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem step_of_ge {s : ℝ} (hs : -1 / 2 ≤ s) : step s = 1 + s := by
  rw [step, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem step_nonneg (s : ℝ) : 0 ≤ step s := by
  rcases le_or_gt s (-1) with h | h
  · exact (step_of_le h).ge
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem step_eq_one_iff {s : ℝ} : step s = 1 ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, step_of_ge (by norm_num), add_zero]⟩
  rcases le_or_gt (-1 / 2) s with h1 | h1
  · rw [step_of_ge h1] at h
    linarith
  · have h2 := Real.smoothTransition.le_one (2 * (1 + s))
    have h3 := Real.smoothTransition.nonneg (2 * (1 + s))
    rw [step] at h
    nlinarith

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*} [FiniteDimensional ℝ D]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] (P : Problem 𝒯 Λ Φ)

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

end Problem

end FurtherProofs.InstantonKnot
