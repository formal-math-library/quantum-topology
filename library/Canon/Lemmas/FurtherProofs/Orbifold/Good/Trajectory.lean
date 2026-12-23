/-
Trajectories as instantons.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeSeparation
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Fredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Obstructions
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.OfSolution

/-!
# Trajectories are instantons

A trajectory of the perturbed Chern-Simons function is a solution of the equation of
anti-self-duality over the cylinder.  Its velocity decays exponentially, so its energy is finite.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.isInstanton`: trajectories are instantons.
* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.surjective_sliceDeriv`: the linearised
  equation at a regular instanton is onto.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (integrable_exp_neg_mul_abs pathForm)

noncomputable section

namespace FurtherProofs.Orbifold

namespace SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N]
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

variable [IsNearlyDouble I N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]

/-- **The linearised equation at a regular instanton** is onto. -/
theorem IsInstanton.surjective_sliceDeriv [ConnectedSpace N] (hS : S.IsRegular)
    {B : ℝ × N → FormSpace} (hB : S.IsInstanton B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) (h : S.IsRegularWith ∅ B) :
    Function.Surjective (S.line.sliceDeriv hB.isConnection hb hC 0) :=
  h.surjective_sliceDeriv hB.isConnection hb hC (hB.isFredholm_sliceDeriv hS hb hC)

end SliceTerm

end FurtherProofs.Orbifold
