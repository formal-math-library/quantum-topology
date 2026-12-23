/-
The operators along a trajectory which are switched to complex linear ones.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectoryTerm

/-!
# Switched operators along trajectories

The operators that orient a trajectory between irreducible critical points, and those that orient a
single critical point, have terms of order zero which depend continuously on two times.

## Main definition

* `FurtherProofs.MonopoleKnot.AreSwitchedTerms hT q γ K N k' B`: the terms for the points `γ a`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_areSwitchedTerms`: the terms along a trajectory.
* `FurtherProofs.MonopoleKnot.exists_areSwitchedTerms_const`: the terms at a single point.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

/-- The operators of the points `γ a` are `K a - T`, and `N a - T` for the complex linear ones.  The
terms that switch between the two have the bounded extensions `B`, and the adjoints extend `k'`. -/
structure AreSwitchedTerms (hT : SolvableOperator (freeOperator (he := he) hn))
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (γ : EReal → BlownUp Y)
    (K N : EReal → End ℝ (FrameFields he SpinorPair))
    (k' : EReal → EReal → End ℝ (FrameFields he SpinorPair))
    (B : C(EReal × EReal, Completion (FrameFields he SpinorPair) →L[ℝ]
      Completion (FrameFields he SpinorPair))) : Prop where
  haveOperators_zero : HaveOperators q γ hn 0 K
  haveOperators_one : HaveOperators q γ hn 1 N
  isSquareTerm : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B
  adjoint_apply (a b : EReal) (v : FrameFields he SpinorPair) :
    ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v

end

section Oriented

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hq : IsTame e.isFrame u q)
  {γ : EReal → BlownUp Y} (h : IsConvergingPoints hT hq.isSmoothMap γ)

include hu hu0 h

/-- The deformed operators of converging points. -/
private theorem IsConvergingPoints.exists_haveOperators (s : ℝ) :
    ∃ K ∈ convergingTerms hT, HaveOperators q γ hn s K := by
  have hB := h.pointTerm_mem hu hu0 hq
  obtain ⟨J, hJ, hJJ, hJT, hI⟩ := exists_extendedI_eq hu hu0 hn hT
  have hJ' := const_mem_convergingTerms hJ
  exact ⟨_, add_mem hB ((convergingTerms hT).smul_mem (sub_mem hJ'
    ((convergingTerms hT).smul_mem (sub_mem (add_mem hB (mul_mem (mul_mem hJ' hB) hJ'))
      (mul_mem (const_mem_convergingTerms hJT) hJ')) (1 / 2 : ℝ))) s), fun a =>
        extendedSection_deformedHessian hn (fun _ _ => extendedSection_extendedHessian hn
          hq.isSmoothMap (h.isConfiguration a) (h.radius_ne_zero a)) hI hJJ s⟩

/-- The terms of converging points. -/
private theorem IsConvergingPoints.exists_areSwitchedTerms :
    ∃ K N k' B, AreSwitchedTerms hT q γ K N k' B := by
  obtain ⟨K, hK, h0⟩ := h.exists_haveOperators hu hu0 hq 0
  obtain ⟨N, hN, h1⟩ := h.exists_haveOperators hu hu0 hq 1
  obtain ⟨k', B, hB, hB'⟩ := exists_isSquareTerm hK hN isConverging_switchTime
  exact ⟨K, N, k', B, h0, h1, hB, hB'⟩

end Oriented

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  (hT : SolvableOperator (freeOperator (he := he) hn)) {c c' : BlownUp Y}

include hu hu0 hq

/-- **The terms at a single point** off the boundary. -/
theorem exists_areSwitchedTerms_const (hc : IsConfiguration e c) (hr : c.radius ≠ 0) :
    ∃ K N k' B, AreSwitchedTerms hT q (fun _ => c) K N k' B := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact (isConvergingPoints_const hq.isSmoothMap hc hr).exists_areSwitchedTerms hu hu0 hq

/-- **The terms along a trajectory** between irreducible critical points. -/
theorem exists_areSwitchedTerms {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) (hc : IsCriticalPoint he u q c)
    (hc' : IsCriticalPoint he u q c') (hr : c.radius ≠ 0) (hr' : c'.radius ≠ 0)
    (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') :
    ∃ K N k' B, AreSwitchedTerms hT q (fun a => EReal.rec c γ c' a) K N k' B := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact (isConvergingPoints_of_isTrajectory hu hu0 hq hγ hc hc' hr hr' h₀
    h₁).exists_areSwitchedTerms hu hu0 hq

end FurtherProofs.MonopoleKnot
