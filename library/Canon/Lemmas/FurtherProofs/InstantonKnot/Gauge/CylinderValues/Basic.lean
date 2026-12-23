/-
First lemmas: the operator of the divergence and the self-dual part.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values

/-!
# The operator of the divergence and the self-dual part: first lemmas

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.cylinder_values`: the values on a cylinder.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[simp]
theorem valueSymbol_zero : valueSymbol V 0 = .id ℝ _ := by
  ext a i : 2
  simp [valueSymbol_apply, symbolMatrix, Matrix.one_apply]

variable [FiniteDimensional ℝ V]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace MetricBundle

omit [FiniteDimensional ℝ V] in
private theorem eq_of_turn_of_form {n : ℕ} {T : MetricFrame I M n} {F F' : MetricBundle T V}
    (h : F.turn = F'.turn) (h' : F.form = F'.form) : F = F' := by
  cases F
  cases F'
  simp_all

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {T : MetricFrame I M 3}

/-- **The values on a cylinder are one-forms.** -/
theorem cylinder_values (F : MetricBundle T V) : F.cylinder.values = F.cylinder.forms := by
  refine eq_of_turn_of_form ?_ ?_
  · funext k p
    ext a i
    have h : PropertyP.valueTurn (T.cylinder.turn k p) = T.cylinder.turn k p := by
      refine (valueTurn_eq_sum (T.cylinder.turn_mem k p)).trans ?_
      simp [MetricFrame.cylinder, Fin.sum_univ_succ, symbolMatrix]
    rw [values_turn_apply, forms_turn_apply, h]
  · funext k i p
    ext a j
    have h (m : Fin 4) : T.cylinder.connection k i p 0 m = 0 := by
      by_cases hk : p ∈ T.cylinder.source k
      · exact T.cylinder_connection_left_zero hk i m
      · have h1 (a b c : Fin 4) : T.cylinder.bracket k a b c p = 0 := by
          rw [MetricFrame.bracket, IsLocalFrameOn.coeff_apply_of_notMem _ hk]
          rfl
        simp [MetricFrame.connection, MetricFrame.leviCivita, h1]
    have h2 : valueForm (T.cylinder.connection k i p) = T.cylinder.connection k i p := by
      simp [valueForm, h]
    rw [values_form_apply, forms_form_apply, h2]

end MetricBundle

end FurtherProofs.InstantonKnot
