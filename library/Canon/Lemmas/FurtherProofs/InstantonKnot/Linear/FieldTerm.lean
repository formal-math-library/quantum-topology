/-
Fields of linear maps over a cylinder as paths of terms of order zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TimeOperator

/-!
# Fields of linear maps over a cylinder

A field of linear maps over the cylinder of a closed manifold acts on square integrable sections. If
it carries smooth sections over each slice to smooth ones, then it is given by a path of operators
over the slice.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.fieldMulL_eq_sliceTerm`
-/

open scoped BoundedContinuousFunction ContDiff ENNReal Manifold RealInnerProductSpace
open Manifold MeasureTheory UniformSpace

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {A : ℝ × N → V →L[ℝ] V}
  {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **Fields of linear maps** over the cylinder are paths of operators over the slice. -/
theorem fieldMulL_eq_sliceTerm (hA : MemLp A ∞ T.cylinder.volume)
    (h : ∀ t (u : SmoothSection F), ∃ w : SmoothSection F, b t u = w ∧ ∀ x, w x = A (t, x) (u x)) :
    fieldMulL T.cylinder.volume A hA = F.sliceTerm b := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hd := F.cylinder.denseRange_jetValue.comp F.cylinder.denseRange_smoothJet
    F.cylinder.jetValue.continuous
  refine ContinuousLinearMap.ext fun f => hd.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => Dense.eq_of_inner_left ℝ hd ?_
  rintro _ ⟨w, rfl⟩
  have hu := isJet_smoothJet u
  have hw := isJet_smoothJet w
  simp only [Function.comp_apply]
  set f := F.cylinder.jetValue (F.cylinder.smoothJet u)
  set g := F.cylinder.jetValue (F.cylinder.smoothJet w)
  have h1 : (fun p => ⟪fieldMulL T.cylinder.volume A hA f p, g p⟫) =ᵐ[T.cylinder.volume]
      fun p => ⟪A p (u.1 p), w.1 p⟫ := by
    filter_upwards [coeFn_fieldMulL hA f, hu.fst_ae_eq, hw.fst_ae_eq] with p h1 h2 h3
    rw [h1]
    exact congrArg₂ (fun a b => ⟪A p a, b⟫) h2 h3
  have h2 := (L2.integrable_inner (𝕜 := ℝ) (fieldMulL T.cylinder.volume A hA f) g).congr h1
  have h3 : ∫ p, ⟪A p (u.1 p), w.1 p⟫ ∂T.cylinder.volume =
      ∫ t, ∫ x, ⟪A (t, x) (u.1 (t, x)), w.1 (t, x)⟫ ∂T.volume := by
    rw [T.volume_cylinder] at h2 ⊢
    exact integral_prod _ h2
  rw [L2.inner_def, integral_congr_ae h1, h3, ← F.sliceEquiv.inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm b f, hu.isSmooth.coeFn_sliceEquiv hu.fst_ae_eq,
    hw.isSmooth.coeFn_sliceEquiv hw.fst_ae_eq] with t h4 h5 h6
  obtain ⟨v, hv, hv'⟩ := h t (hu.isSmooth.path t)
  have h7 : F.sliceEquiv (F.sliceTerm b f) t = (v : Completion (SmoothSection F)) :=
    h4.trans ((congrArg (b t) h5).trans hv)
  have h8 : F.sliceEquiv g t = (hw.isSmooth.path t : Completion (SmoothSection F)) := h6
  rw [h7, h8, Completion.inner_coe, SmoothSection.inner_def]
  simp only [hv']
  rfl

end FurtherProofs.InstantonKnot.MetricBundle
