/-
The trivial connection as a flat connection with functional zero.
-/
import Canon.Gauge.ChernSimons
import Canon.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.ChernSimons.Form
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# A witness for Chern–Simons values

Over every manifold the trivial connection is flat and its functional is zero, and `SU(2)` is a
compact, simple, simply connected group: the class `0` is a value wherever values are defined.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {n : ℕ}

/-- Over every manifold there is a flat connection whose functional is zero. -/
theorem exists_connection_isFlat_chernSimons_eq_zero (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    ∃ A : Connection I M G, A.IsFlat ∧ chernSimons o A = 0 := by
  refine ⟨Connection.trivial I M G, fun x => ?_, ?_⟩
  · have h0 : Manifold.extDeriv I (Connection.trivial I M G).toFun = 0 := by
      have h := Manifold.extDeriv_smul (I := I) (0 : ℝ)
        (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      rw [zero_smul, zero_smul] at h
      exact h
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0, w 1] := by
      funext j
      fin_cases j <;> rfl
    rw [hw]
    refine (congrArg (Manifold.extDeriv I (Connection.trivial I M G).toFun x ![w 0, w 1] + ·)
      (Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
        (Connection.trivial I M G).toFun (Connection.trivial I M G).toFun x (w 0) (w 1))).trans ?_
    rw [h0]
    have h2 : ∀ v : TangentSpace I x, Connection.trivial I M G x ![v] = 0 := fun _ => rfl
    simp [h2]
  · have h : chernSimons.form (Connection.trivial I M G) = fun x => 0 :=
      funext (Connection.csFormOf_trivial (traceCLM n) (2 / 3))
    unfold chernSimons
    rw [h]
    unfold Manifold.integral
    split_ifs
    · exact mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun c =>
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _)
    · exact mul_zero _

/-- The group `SU(2)` is compact, simple and simply connected. -/
theorem isCompactSimplyConnectedSimple_su_two :
    IsCompactSimplyConnectedSimple (Matrix.specialUnitaryGroup (Fin 2) ℂ) where
  isUnit := fun _ hg => isUnit_of_mem_specialUnitaryGroup hg
  isCompact := isCompact_specialUnitaryGroup
  simplyConnectedSpace := simplyConnectedSpace_specialUnitaryGroup_two
  exists_mul_ne_mul := exists_mul_ne_mul_lieAlgebra_specialUnitaryGroup_two
  eq_bot_or_eq_of_ideal := eq_bot_or_eq_of_ideal_lieAlgebra_specialUnitaryGroup_two

end Gauge
