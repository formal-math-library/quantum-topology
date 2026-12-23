/-
A perturbation of the equation of anti-self-duality for another Riemannian metric.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# Components for metrics which agree off a compact set

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.components_of_eq_one`: where the metrics agree
  the components are the same.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.exists_enorm_components_le`: the size of the
  components for metrics which are equal off a compact set.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace Majorant)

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
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {G : T.Stretch}

namespace MetricFrame.Stretch

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable {n : ℕ} {T : MetricFrame I M n} (G : T.Stretch) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (a b : M → PiLp 2 fun _ : Fin n => V)

/-- Where the metrics agree the components are the same. -/
theorem components_of_eq_one {x : M} (h : G.toFun x = 1) : G.components a x = a x := by
  ext i : 1
  rw [components_apply, h]
  simp [Matrix.one_apply]

/-- **The size of the components** for metrics which are equal off a compact set. -/
theorem exists_enorm_components_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set M} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ C : ℝ≥0, ∀ (a : M → PiLp 2 fun _ : Fin n => V) (x : M), ‖G.components a x‖ₑ ≤ C * ‖a x‖ₑ := by
  obtain ⟨B, hB⟩ := G.exists_abs_le hK
  refine ⟨1 + (√n * (n * |B|)).toNNReal, fun a x => ?_⟩
  by_cases hx : x ∈ K
  · rw [← G.componentMap_apply]
    refine ((G.componentMap V x).le_opENorm (a x)).trans (mul_le_mul_left ?_ _)
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (G.norm_componentMap_le (abs_nonneg B) fun i j =>
      (hB x hx i j).trans (le_abs_self B))).trans (ENNReal.coe_le_coe.2 le_add_self)
  · rw [G.components_of_eq_one a (h x hx)]
    exact le_mul_of_one_le_left zero_le (ENNReal.coe_le_coe.2 le_self_add)

end MetricFrame.Stretch

end FurtherProofs.InstantonKnot
