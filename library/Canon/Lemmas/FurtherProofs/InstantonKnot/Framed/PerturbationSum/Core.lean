/-
Sums and multiples of perturbations of the equation of anti-self-duality.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize

/-!
# Multiples of smooth sections

* `FurtherProofs.InstantonKnot.MetricBundle.orderSize_const_smul`: the sizes of the derivatives of
  all orders of a multiple of a smooth section.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The sizes of the derivatives of all orders of a multiple of a smooth section. -/
theorem MetricBundle.orderSize_const_smul {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {f : M → V} (m : ℕ) (hf : F.IsSmooth f) (c : ℝ) (x : M) :
    F.orderSize m (fun y => c • f y) x = ‖c‖ₑ * F.orderSize m f x := by
  induction m generalizing V with
  | zero => exact enorm_smul c (f x)
  | succ m ih =>
    rw [orderSize_succ, orderSize_succ, funext fun y => gradient_const_smul (hf.isDiffAt y) c,
      ih (isSmooth_gradient hf), enorm_smul, mul_add]

end FurtherProofs.InstantonKnot
