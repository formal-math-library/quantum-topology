/-
The terms of order zero of the linearised monopole equations along a flow line converge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedLabels

/-!
# The terms along a flow line

The terms of order zero in the extended Hessians of the pairs on a flow line between non-degenerate
monopoles are a bounded continuous path, which tends to those of the two monopoles.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isTrajectoryPath_blowUp`: the path of operators
  for the trajectory above a flow line.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_tendsto_limitTerm`: the terms and their limits.
-/

open Set Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Images of converging paths. -/
private theorem exists_image {X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (L : X →L[ℝ] X') {B : ℝ →ᵇ X} {a b : X} {a' b' : X'}
    {β : ℝ → X'} (ha : Tendsto B atBot (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (h : ∀ t, L (B t) = β t) (ha' : L a = a') (hb' : L b = b') :
    ∃ C : ℝ →ᵇ X', (∀ t, C t = β t) ∧ Tendsto C atBot (𝓝 a') ∧ Tendsto C atTop (𝓝 b') := by
  subst ha' hb'
  exact ⟨L.compLeftContinuousBounded ℝ B, h, (L.continuous.tendsto a).comp ha,
    (L.continuous.tendsto b).comp hb⟩

/-- The free operator is solvable. -/
theorem solvableOperator_of_isLocalFrameOn {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    SolvableOperator (freeOperator hn) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact solvableOperator_freeOperator hu hu0 hn

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)

include hx hy hz

/-- **The path of operators** for the trajectory of the blow-up above a flow line. -/
theorem exists_isTrajectoryPath_blowUp
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
    (hT : SolvableOperator (freeOperator hn)) (t₀ : ℝ) : ∃ b b' P K B,
      IsTrajectoryPath hT D.perturbation (fun t => blowUp D.frame (z t)) x y t₀ b b' P K B ∧
        IsPointPath hn D.perturbation (blowUp D.frame x) b ∧
        IsPointPath hn D.perturbation (blowUp D.frame y) b' ∧
        (∀ s, HasGap (freeOperator hn) 0 (b s)) ∧ ∀ s, HasGap (freeOperator hn) 0 (b' s) := by
  have hzs := isSmoothField_slice hz.smooth
  have hxr := (isConfiguration_blowUp D.isLocalFrameOn hx.1.smooth hx.1.spinor_ne_zero).2.ne'
  have hyr := (isConfiguration_blowUp D.isLocalFrameOn hy.1.smooth hy.1.spinor_ne_zero).2.ne'
  obtain ⟨b, h1, h2, -⟩ := exists_isTrajectoryPath D.contMDiff_field D.field_ne_zero hT D.isTame
  obtain ⟨P, K, B, hP⟩ := h2 (isTrajectory_blowUp D.contMDiff_field D.field_ne_zero D.isTame hz hx.1
    hy.1 ⟨hx.1.isCriticalPoint, rfl⟩ ⟨hy.1.isCriticalPoint, rfl⟩) hx.1.isCriticalPoint
      hy.1.isCriticalPoint hxr hyr
      (tendsToPoint_blowUp D.isLocalFrameOn hzs hx.1.smooth hx.1.spinor_ne_zero hz.tendsto_atBot)
      (tendsToPoint_blowUp D.isLocalFrameOn hzs hy.1.smooth hy.1.spinor_ne_zero hz.tendsto_atTop) t₀
  rw [blowDown_blowUp D.isLocalFrameOn hx.1.smooth hx.1.spinor_ne_zero,
    blowDown_blowUp D.isLocalFrameOn hy.1.smooth hy.1.spinor_ne_zero] at hP
  obtain ⟨-, h3, h4⟩ := h1 _ hx.2 hxr
  obtain ⟨-, h3', h4'⟩ := h1 _ hy.2 hyr
  exact ⟨_, _, P, K, B, hP, h3, h3', h4, h4'⟩

/-- **The terms along a flow line** tend to those of the limits. -/
theorem exists_tendsto_limitTerm : ∃ B : ℝ →ᵇ D.ZeroTerm,
    (∀ t, B t = D.limitTerm (isSmoothField_slice hz.smooth t)) ∧
      Tendsto B atBot (𝓝 (D.limitTerm hx.1.smooth)) ∧
        Tendsto B atTop (𝓝 (D.limitTerm hy.1.smooth)) := by
  obtain ⟨b, b', P, K, B, h, h0, h1, -, -⟩ := exists_isTrajectoryPath_blowUp hx hy hz
    (solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero (contMDiff_direction
      D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)) 0
  have hb := (hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame hx.1 hy.1).2.2.2.2
  exact exists_image (termCongr D.sectionEquiv) (h.tendsto_atBot 0) (h.tendsto_atTop 0)
    (fun t => termCongr_apply_zero _ (hb t) (h.isPointPath t))
    (termCongr_apply_zero hx.1.smooth
      (blowDown_blowUp D.isLocalFrameOn hx.1.smooth hx.1.spinor_ne_zero) h0)
    (termCongr_apply_zero hy.1.smooth
      (blowDown_blowUp D.isLocalFrameOn hy.1.smooth hy.1.spinor_ne_zero) h1)

end SliceDatum

end FurtherProofs.MonopoleKnot
