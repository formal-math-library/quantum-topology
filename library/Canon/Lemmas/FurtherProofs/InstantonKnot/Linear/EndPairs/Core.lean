/-
The linearised equation of anti-self-duality on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol

/-!
# The deformation operator on cylindrical ends

On a cylindrical end of a four-manifold the one-forms with imaginary values, and also the values of
the deformation operator, are the pairs of a section and a one-form over the slices.  The symbol of
the operator is the identity in the direction of the time, and that of the extended Hessian in the
directions of the slices.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.isParallel_zero`: the symbol in the direction of
  the time is parallel.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **On a cylinder the symbol in the direction of the time is parallel.** -/
theorem IsParallelSymbol.isParallel_zero [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {F : MetricBundle T.cylinder V} {F' : MetricBundle T.cylinder W} {γ : Fin (n + 1) → V →L[ℝ] W}
    (h : IsParallelSymbol F F' γ) : IsParallel F F' (γ 0).toLinearMap where
  turn {k p} hk v := by
    refine (h.turn hk 0 v).trans ((Fin.sum_univ_succ _).trans ?_)
    show (1 : ℝ) • γ 0 (F.turn k p v) + ∑ j : Fin n, (0 : ℝ) • γ j.succ (F.turn k p v) = _
    simp
  form {k p} hk i v := (h.form hk i 0 v).trans (by
    rw [Finset.sum_eq_zero fun m _ => ?_, sub_zero]
    · rfl
    · rw [T.cylinder_connection_right_zero hk, zero_smul])

end FurtherProofs.InstantonKnot
