/-
Trajectories as instantons.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeSeparation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Fredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Obstructions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Basic

/-!
# Trajectories are instantons

A trajectory of the perturbed Chern-Simons function is a solution of the equation of
anti-self-duality over the cylinder.  Its velocity decays exponentially, so its energy is finite.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.isInstanton`: trajectories are instantons.
* `FurtherProofs.InstantonKnot.SliceTerm.IsInstanton.surjective_sliceDeriv`: the linearised
  equation at a regular instanton is onto.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Gradient lines are solutions. -/
theorem IsFlowLine.isSolutionOn {s : Set ℝ} (h : S.IsFlowLine s a) :
    S.IsSolutionOn s (pathForm a) where
  isConnection := h.isConnectionPath.isConnection_pathForm
  selfDualCurvature_add t ht y i := by
    have h1 := h.isConnectionPath.isConnection_pathForm
    rw [QuaternionBundle.selfDualCurvature, PropertyP.selfDual,
      h.isConnectionPath.curvature_pathForm_zero, h.velocity_eq ht,
      F.curvature_cylinder_succ (h1.1.isDiffAt _), add_assoc]
    exact neg_add_cancel (S.gradient (a t) y i)

/-- **Trajectories are instantons.** -/
theorem IsTrajectory.isInstanton [CompactSpace N] (h : S.IsTrajectory X Y a) :
    S.IsInstanton (pathForm a) where
  toIsSolutionOn := h.isFlowLine.isSolutionOn
  integrable := by
    obtain ⟨δ, hδ, C, hC⟩ := h.exists_velocity_le
    have h1 : Integrable fun t : ℝ => Real.exp (-(2 * δ) * |t|) :=
      integrable_exp_neg_mul_abs (by positivity)
    refine ((h1.const_mul (C ^ 2)).mul_const (T.volume.real univ)).mono'
      h.isFlowLine.isSolutionOn.isConnection.continuous_sliceEnergy.aestronglyMeasurable
        (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (F.sliceEnergy_nonneg _ _),
      h.isFlowLine.isSolutionOn.sliceEnergy_eq (mem_univ t)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_const (C ^ 2 * Real.exp (-(2 * δ) * |t|))) (.of_forall fun y => ?_)).trans_eq ?_
    · have h2 := hC t y
      rw [h.isFlowLine.velocity_eq (mem_univ t), norm_neg] at h2
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    · rw [integral_const, smul_eq_mul, mul_comm]

variable [T2Space N] [CompactSpace N] [SecondCountableTopology N]

/-- **The linearised equation at a regular instanton** is onto. -/
theorem IsInstanton.surjective_sliceDeriv [ConnectedSpace N] (hS : S.IsRegular)
    {B : ℝ × N → FormSpace} (hB : S.IsInstanton B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) (h : S.IsRegularWith ∅ B) :
    Function.Surjective (S.line.sliceDeriv hB.isConnection hb hC 0) := by
  have h1 := hB.isFredholm_sliceDeriv hS hb hC
  have := h1.isClosed_range.isComplete.completeSpace_coe
  refine LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1
    ((Submodule.eq_bot_iff _).2 fun p hp => ?_))
  obtain ⟨ψ, hψ, hpψ⟩ := exists_isObstruction hB.isConnection hb hC (p := p) fun J => by
    rw [real_inner_comm]
    exact hp _ ⟨J, rfl⟩
  obtain rfl := h ψ hψ (by simp)
  refine Lp.ext ?_
  filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h3 h4
  rw [h4]
  exact toForm.injective (h3.trans (map_zero toForm).symm)

end SliceTerm

end FurtherProofs.InstantonKnot
