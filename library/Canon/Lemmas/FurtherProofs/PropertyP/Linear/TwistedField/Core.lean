/-
Operators of Dirac type on twisted functions whose part of order zero is a field of linear maps.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MeasureTheory.FieldMulL

/-!
# Multiplication by the adjoint field

* `FurtherProofs.PropertyP.memLp_top_adjoint`: the adjoint field is essentially bounded.
* `FurtherProofs.PropertyP.adjoint_fieldMulL`: the adjoint of multiplication by a field is
  multiplication by the adjoint field.
-/

open scoped ContDiff ENNReal Topology RealInnerProductSpace
open Set  MeasureTheory

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The adjoint field is essentially bounded. -/
theorem memLp_top_adjoint {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : X → V →L[ℝ] W}
    (hA : MemLp A ∞ μ) : MemLp (fun x => ContinuousLinearMap.adjoint (A x)) ∞ μ :=
  hA.of_le (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA.1)
    (ae_of_all _ fun _ => (LinearIsometryEquiv.norm_map _ _).le)

/-- **The adjoint of multiplication by a field** is multiplication by the adjoint field. -/
theorem adjoint_fieldMulL {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : X → V →L[ℝ] W}
    (hA : MemLp A ∞ μ) : ContinuousLinearMap.adjoint (fieldMulL μ A hA) =
      fieldMulL μ (fun x => ContinuousLinearMap.adjoint (A x)) (memLp_top_adjoint hA) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f => ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldMulL hA f, coeFn_fieldMulL (memLp_top_adjoint hA) g] with x h1 h2
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]

end FurtherProofs.PropertyP
