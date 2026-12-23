/-
The limits of the operators along trajectories have no imaginary eigenvalue.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PointOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectoryTerm

/-!
# The gap of the operators at the ends

The operator of a non-degenerate critical point off the boundary has no imaginary eigenvalue, nor
has its adjoint on the completion.  So the operators along a trajectory between such points have a
gap at both ends.

## Main results

* `FurtherProofs.MonopoleKnot.eq_zero_of_isWeakEigenvector`: the operator of a critical point.
* `FurtherProofs.MonopoleKnot.exists_isGappedTerm_trajectory`: the operators along a trajectory.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c c' : BlownUp Y}
  (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c') (hr : c.radius ≠ 0)
  (hr' : c'.radius ≠ 0)

include hu hu0 hq hc hr

/-- **The adjoint of the operator of a non-degenerate critical point** has no imaginary
eigenvalue. -/
theorem eq_zero_of_isWeakEigenvector {Q Q' : End ℝ (FrameFields he SpinorPair)}
    (hQ : ∀ v : FrameFields he SpinorPair, extendedSection (deformedHessian he u q 0 c
      (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) {τ : ℝ} {x y : Completion (FrameFields he SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + Q') 0 τ x y) : x = 0 ∧ y = 0 := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨Q₀, Q₁, Q₀', Q₁', hb, -, hQ₀⟩ := exists_deformedHessian_eq hu hu0 hn hq hT hc.1 hr
  have h1 : Q₀ = Q := LinearMap.ext fun v => by
    have h2 := DFunLike.coe_injective ((hQ₀ 0 v).symm.trans (hQ v))
    rwa [zero_smul, add_zero, sub_left_inj] at h2
  refine eq_zero_of_isWeakEigenvector_of_forall (hasSmoothCore_freeOperator hu hu0 hn hT)
    (fun n => h1 ▸ (hb n).1) (fun w v hv => ?_)
      (fun w w' μ h1 h2 => eq_zero_of_extendedHessian hu hu0 hq hc.1 hr hc h1 h2) hQQ' h
  rw [← hQ, ← hv, LinearEquiv.symm_apply_apply]
  simp [deformedHessian]

include hc' hr' in
/-- **The operators along a trajectory** between non-degenerate critical points off the boundary
have a gap at both ends. -/
theorem exists_isGappedTerm_trajectory (hT : SolvableOperator (freeOperator hn))
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') :
    ∃ (B₀ : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair))
      (K : ℝ → End ℝ (FrameFields he SpinorPair)) (B : _)
      (K₀' : End ℝ (FrameFields he SpinorPair)), IsGappedTerm hT 0 B₀ K B ∧
      (∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q 0 (γ t)
        (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v)) ∧
      (∀ v : FrameFields he SpinorPair, ContinuousLinearMap.adjoint B₀ v = K₀' v) ∧
      ∀ τ x y, IsWeakEigenvector (-freeOperator hn + K₀') 0 τ x y → x = 0 ∧ y = 0 := by
  obtain ⟨K₀, K₁, K₀', K₁', K, K', hK, h⟩ := exists_isConvergingTerm_deformedHessian hu hu0 hq hT hγ
    hc.1 hc'.1 hr hr' h₀ h₁ (s := fun _ => 0) isBddSmooth_zero tendsto_const_nhds tendsto_const_nhds
  obtain ⟨-, -, B₁, -, -, -, -, h2, h3⟩ := hK.exists_isOrderZero
  obtain ⟨B₀, B, hB, h4, h5⟩ := hK.exists_isGappedTerm (δ := 0) fun τ x y =>
    eq_zero_of_isWeakEigenvector hu hu0 hq hc' hr' (fun v => (h v).2.2) fun v w => by
      rw [← Completion.inner_coe (K₁ v), ← Completion.inner_coe v, ← h2, h3]
  refine ⟨B₀, K, B, K₀', hB, fun t v => (h v).1 t, h5, fun τ x y =>
    eq_zero_of_isWeakEigenvector hu hu0 hq hc hr (fun v => (h v).2.1) fun v w => ?_⟩
  rw [← Completion.inner_coe (K₀ v), ← Completion.inner_coe v, ← h4, ← h5,
    ContinuousLinearMap.adjoint_inner_right]

end FurtherProofs.MonopoleKnot
