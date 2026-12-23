/-
Solutions of the equations which orient monopoles decay with the right hand side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallerPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowSolutions

/-!
# Solutions gain decay

The operators which orient monopoles act on the paths that decay exponentially late.  There a
solution decays as fast as the right hand side does, up to a small rate.  The late limit has no
eigenvalue with a small positive real part.

## Main result

* `FurtherProofs.MonopoleKnot.exists_gains`: solutions gain decay from the right hand side.
-/

open Asymptotics Filter Manifold Module Set Topology UniformSpace
open FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  (hT : SolvableOperator (freeOperator (he := he) hn))

include hu hu0 in
/-- **Solutions gain decay** from the right hand side. -/
theorem exists_gains {B₁ : Completion (FrameFields he SpinorPair) →L[ℝ]
      Completion (FrameFields he SpinorPair)} {Q' : End ℝ (FrameFields he SpinorPair)}
    (hQ' : ∀ v : FrameFields he SpinorPair, ContinuousLinearMap.adjoint B₁ v = Q' v) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      (∀ τ x y, IsWeakEigenvector (-freeOperator hn + Q') δ τ x y → x = 0 ∧ y = 0) ∧
      ∀ {K : ℝ → End ℝ (FrameFields he SpinorPair)} {B : ℝ →ᵇ Completion (FrameFields he SpinorPair)
          →L[ℝ] Completion (FrameFields he SpinorPair)}, IsOrderZero hT K B →
        Tendsto B atTop (𝓝 B₁) → ∀ P : MonopoleFloer.ExtendedPath Y → MonopoleFloer.ExtendedPath Y,
          (∀ v w : slowPaths Y 0, P v = w →
            SolvesPath (freeOperator hn) K (slowSections he 0 w) (slowSections he 0 v)) →
          Gains (slowPaths Y 0) (slowPaths Y δ) P := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨γ, hγ, h1, h2⟩ := hT.toRegularOperator.exists_isBigO_atTop_of_decay hQ'
  refine ⟨γ, hγ, fun δ hδ hδγ => ⟨fun τ x y => h1 δ τ x y hδ.ne' ((abs_of_pos hδ).trans_le hδγ.le),
    fun {K B} hK hB P hP v hv hPv => ?_⟩⟩
  have hPv' : P v ∈ slowPaths Y 0 :=
    ⟨hPv.1, hPv.2.1, hPv.2.2.1.imp fun r hr => ⟨hδ.trans hr.1, hr.2⟩, hPv.2.2.2⟩
  have hsol := hP ⟨v, hv⟩ ⟨P v, hPv'⟩ rfl
  obtain ⟨hp, ⟨r, hr, C, hC⟩, hp'⟩ := (mem_range_slowSections_iff e.isFrame 0).1 ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨hf, ⟨r', hr', C', hC'⟩, -⟩ :=
    (mem_range_slowSections_iff e.isFrame δ).1 ⟨⟨P v, hPv⟩, rfl⟩
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hcont {p : ℝ → FrameFields e.isFrame SpinorPair} (hp : IsSmoothFamily fun t => ⇑(p t)) :
      Continuous fun t => (p t : Completion (FrameFields e.isFrame SpinorPair)) := by
    simpa only [hT.embed_zero] using (hJ.continuous_embed hp 0)
  -- the square means of fields with exponential bounds
  have hO {p : ℝ → FrameFields e.isFrame SpinorPair} {C r s : ℝ} (hs : s ≤ r)
      (h : ∀ t ≥ 0, ∀ y, ‖p t y‖ ≤ C * Real.exp (-r * t)) :
      (fun t => (p t : Completion (FrameFields e.isFrame SpinorPair))) =O[atTop]
        fun t => Real.exp (-s * t) := by
    refine .of_bound (√((frameVolume e.toFun).real univ) * |C|)
      ((eventually_ge_atTop 0).mono fun t ht => ?_)
    rw [Completion.norm_coe, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
    refine norm_le_of_forall_norm_le (by positivity) fun y => (h t ht y).trans ?_
    exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
      (abs_nonneg C)
  obtain ⟨s, hδs, hs⟩ := exists_between (lt_min hr' hδγ)
  obtain ⟨D, hD⟩ := (h2 (hK.isWeak hsol) B.continuous (hcont hf) (hcont hp) hB r hr (hO le_rfl hC)
    (min r' γ) (min_le_right _ _) (hO (min_le_left _ _) hC') s hs).bound
  obtain ⟨E, hE⟩ := exists_norm_apply_le_exp hu hu0 hT hK hp hf hsol (r := s) (D := max D |C'|) (by
    filter_upwards [hD, eventually_ge_atTop 0] with t ht ht0
    rw [Completion.norm_coe, Real.norm_eq_abs, Real.abs_exp] at ht
    refine ⟨ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun y =>
      (hC' t ht0 y).trans (mul_le_mul ((le_abs_self C').trans (le_max_right _ _))
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((abs_nonneg C').trans (le_max_right _ _)))⟩
    nlinarith [min_le_left r' γ])
  obtain ⟨w, hw⟩ := (mem_range_slowSections_iff e.isFrame δ).2 ⟨hp, ⟨s, hδs, E, hE⟩, hp'⟩
  have h3 : (w : MonopoleFloer.ExtendedPath Y) = v := funext fun t =>
    extendedSection.injective (congrArg DFunLike.coe (congrFun hw t))
  exact h3 ▸ w.2

end FurtherProofs.MonopoleKnot
