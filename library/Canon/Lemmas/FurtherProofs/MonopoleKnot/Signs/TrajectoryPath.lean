/-
Trajectories between irreducible critical points as converging paths on the blow-up.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowPath
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# Trajectories as converging paths

The pairs below a trajectory between irreducible critical points form a flow line, so they are
bounded with all their derivatives.  The radius of the trajectory is the norm of their spinors.  It
is bounded from below, and so the trajectory itself is bounded with all its derivatives too.

## Main result

* `FurtherProofs.MonopoleKnot.isConvergingPath_of_isTrajectory`: trajectories are bounded with all
  their derivatives and tend to their ends in every order.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction)

/-- The inverse of a path of numbers that is bounded from below is bounded with all derivatives, if
the square of the path is. -/
theorem isBddSmooth_inv {r : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hr : ∀ t, m ≤ r t)
    (h : ∀ j, IsBddSmooth j fun t => r t ^ 2) (j : ℕ) : IsBddSmooth j fun t => (r t)⁻¹ := by
  have h0 : ∀ t, 0 < r t := fun t => hm.trans_le (hr t)
  have hb : ∀ t, ‖(r t)⁻¹‖ ≤ m⁻¹ := fun t => by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (h0 t).le)]
    exact inv_anti₀ hm (hr t)
  obtain ⟨-, d, hd, -⟩ := h 1
  have hd' : ∀ j, IsBddSmooth j d := fun j => by
    have h1 := forall_isBddSmooth_deriv h j
    rwa [funext fun t => (hd t).deriv] at h1
  have hi : ∀ t, HasDerivAt (fun s => (r s)⁻¹)
      (-(1 / 2 : ℝ) • (d t * ((r t)⁻¹ * ((r t)⁻¹ * (r t)⁻¹)))) t := fun t => by
    have h1 : HasDerivAt r (d t / (2 * r t)) t := by
      have h2 := (hd t).sqrt (pow_pos (h0 t) 2).ne'
      simpa only [Real.sqrt_sq (h0 _).le] using h2
    refine (h1.fun_inv (h0 t).ne').congr_deriv ?_
    have h2 := (h0 t).ne'
    rw [smul_eq_mul]
    field_simp
  induction j with
  | zero => exact ⟨continuous_iff_continuousAt.2 fun t => (hi t).continuousAt, _, hb⟩
  | succ j ih =>
    exact ⟨⟨_, hb⟩, _, hi, ((hd' j).bilinear (ih.bilinear (ih.bilinear ih
      (ContinuousLinearMap.mul ℝ ℝ)) (ContinuousLinearMap.mul ℝ ℝ))
        (ContinuousLinearMap.mul ℝ ℝ)).map (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  (hT : SolvableOperator (freeOperator (he := he) hn)) {a b : CriticalClass he u q}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {c c' : BlownUp Y}
  (hc : IsCriticalPoint he u q c) (hc' : IsCriticalPoint he u q c') (hr : c.radius ≠ 0)
  (hr' : c'.radius ≠ 0) (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' hr hr' h₀ h₁

/-- **Trajectories between irreducible critical points are converging paths** off the boundary. -/
theorem isConvergingPath_of_isTrajectory :
    IsConvergingPath hT (pairSection he hc.1.1) (pairSection he hc'.1.1)
        (fun t => pairSection he (hγ.2.1 t).1) ∧
      (∀ j, IsBddSmooth j fun t => (γ t).radius) ∧ ∃ r₀ > 0, ∀ t, r₀ ≤ (γ t).radius := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hz := isFlowLine_blowDown hu hu0 hq hγ hc.1 hc'.1 h₀ h₁
  have hp := (hz.isConvergingPath hu hu0 hT hq (isStationary_blowDown hu hu0 hq hc)
    (isStationary_blowDown hu hu0 hq hc')).1.isBddFieldPath
  have hpos := radius_pos_of_isTrajectory hu hu0 hq hγ hc.1 hr h₀
  -- the radius is bounded from below
  obtain ⟨r₀, hr₀, hle⟩ : ∃ r₀ > 0, ∀ t, r₀ ≤ (γ t).radius := by
    obtain ⟨L, hL, h1⟩ := exists_isCompact_of_tendsto
      (hγ.1.2.continuous.inv₀ fun t => (hpos t).ne') (h₀.2.1.inv₀ hr) (h₁.2.1.inv₀ hr')
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn continuousOn_id
    have h2 : ∀ t, (γ t).radius⁻¹ ≤ C := fun t => (le_abs_self _).trans (hC _ (h1 t))
    have h3 := (inv_pos.2 (hpos 0)).trans_le (h2 0)
    exact ⟨C⁻¹, inv_pos.2 h3, fun t => inv_le_of_inv_le₀ (hpos t) (h2 t)⟩
  -- the spinor part of the pairs below is that of the trajectory times the radius
  have hP := fieldMul_mem_adjointableTerms (e := e) h (contMDiff_const (c := sectionSpinor))
  set P := fieldMul e (contMDiff_const (c := sectionSpinor))
  obtain ⟨_, hP, -⟩ := hP
  set p := fun t => pairSection e.isFrame (isSmoothField_slice hz.smooth t)
  set w := fun t => pairSection e.isFrame (hγ.2.1 t).1
  have hs : ∀ n j, IsBddSmooth j fun t => hT.embed n (P (p t)) := fun n j => by
    simpa only [SolvableOperator.scaleMap_embed] using
      (hp n j).map (SolvableOperator.scaleMap (hP n).1)
  have h2 : ∀ t, P (p t) = (γ t).radius • P (w t) := fun t => FrameFields.ext' (funext fun y => by
    rw [FrameFields.coe_smul, Pi.smul_apply]
    simp only [P, p, w, fieldMul_apply, pairSection, FrameFields.coe_mk, extendedSection_apply,
      sectionSpinor_apply]
    exact (WithLp.ofLp_injective 2) (Prod.ext (smul_zero _).symm rfl))
  have h3 : ∀ t, w t = p t - P (p t) + P (w t) := fun t => FrameFields.ext' (funext fun y => by
    rw [FrameFields.coe_add, FrameFields.coe_sub, Pi.add_apply, Pi.sub_apply]
    simp only [P, p, w, fieldMul_apply, pairSection, FrameFields.coe_mk, extendedSection_apply,
      sectionSpinor_apply]
    exact (WithLp.ofLp_injective 2) (Prod.ext (by simp [BlownUp.blowDown]) (by simp)))
  have h4 : ∀ t, ‖P (w t)‖ = 1 := fun t => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      FrameFields.inner_def, one_pow, ← (hγ.2.1 t).2.2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [P, w, fieldMul_apply, pairSection, extendedSection_apply, sectionSpinor_apply]
  -- so the radius is the norm of this part
  have h5 : ∀ j, IsBddSmooth j fun t => (γ t).radius ^ 2 := fun j => by
    convert (hs 0 j).bilinear (hs 0 j) (innerSL ℝ) using 2 with t
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hT.norm_embed, h2, pow_zero]
    simp [norm_smul, h4]
  have h6 := isBddSmooth_inv hr₀ hle h5
  have h7 : ∀ t, w t = p t - P (p t) + (γ t).radius⁻¹ • P (p t) := fun t => by
    rw [h2, smul_smul, inv_mul_cancel₀ (hpos t).ne', one_smul, ← h2, ← h3]
  refine ⟨⟨fun n j => ?_, tendsto_embed_pairSection h _ hc.1.1 ⟨h₀.1, h₀.2.2⟩,
    tendsto_embed_pairSection h _ hc'.1.1 ⟨h₁.1, h₁.2.2⟩⟩, fun j => ?_, r₀, hr₀, hle⟩
  · change IsBddSmooth j fun t => hT.embed n (w t)
    simp only [h7, map_add, map_sub, map_smul]
    exact ((hp n j).sub (hs n j)).add ((h6 j).bilinear (hs n j) (ContinuousLinearMap.lsmul ℝ ℝ))
  · convert (h5 j).bilinear (h6 j) (ContinuousLinearMap.mul ℝ ℝ) using 2 with t
    have h8 := (hpos t).ne'
    rw [ContinuousLinearMap.mul_apply']
    field_simp

end FurtherProofs.MonopoleKnot
