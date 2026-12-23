/-
Trajectories as solutions on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CylinderCut
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Near
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.OfSolution

/-!
# Trajectories are solutions

A trajectory of the perturbed Chern-Simons function is a solution of the equation of
anti-self-duality on the cylinder, with the same limits.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.pathForm_mem_near`,
  `FurtherProofs.Orbifold.SliceDatum.pathForm_mem_withLimits`: the limits.
* `FurtherProofs.Orbifold.SliceDatum.equation_family_eq_zero_iff_isSolutionOn`: the equation
  on the cylinder with the slice term.
* `FurtherProofs.Orbifold.SliceDatum.pathForm_mem_solutions`: the solution.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (norm_pathForm pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {X Y : {B // N.term.IsCritical B}}
  {A : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- A trajectory is **near its limits** on the ends of the cylinder. -/
theorem pathForm_mem_near (hE : finrank ℝ E = 3) (h : N.term.IsTrajectory X.1 Y.1 A) :
    pathForm A ∈ N.cylinder.near fun | .inl _ => X | .inr _ => Y := by
  have hφ : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × N.Slice => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have h0 := X.2.isSolutionOn.isConnection.lineMap Y.2.isSolutionOn.isConnection hφ
  have h1 {p : ℝ × N.Slice} (hp : p.1 ≤ 0) := (congrArg (AffineMap.lineMap (liftForm (X.1 p.2))
    (liftForm (Y.1 p.2))) (Real.smoothTransition.zero_of_nonpos hp)).trans
      (AffineMap.lineMap_apply_zero _ _)
  have h2 {p : ℝ × N.Slice} (hp : 1 ≤ p.1) := (congrArg (AffineMap.lineMap (liftForm (X.1 p.2))
    (liftForm (Y.1 p.2))) (Real.smoothTransition.one_of_one_le hp)).trans
      (AffineMap.lineMap_apply_one _ _)
  refine ⟨_, 0, h0, h.isNear hE h0 (R := 1) (fun t ht y => h1 (p := (t, y)) (by linarith))
    fun t ht y => h2 (p := (t, y)) ht, fun k t y ht => ?_⟩
  rcases k with k | k
  · exact h1 (p := (t + -1, y)) (by linarith [show 0 < -1 * t from ht])
  · exact h2 (p := (t + 1, y)) (by linarith [show 0 < 1 * t from ht])

/-- **The limits** of a trajectory. -/
theorem pathForm_mem_withLimits (hE : finrank ℝ E = 3) (h : N.term.IsTrajectory X.1 Y.1 A) :
    pathForm A ∈ N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧) := by
  convert N.cylinder.near_subset _ (pathForm_mem_near hE h) using 3 with k
  rcases k with k | k <;> rfl

/-- **The equation on the cylinder** is that with the slice term. -/
theorem equation_family_eq_zero_iff_isSolutionOn {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {C : Λ → (ℝ × N.Slice → FormSpace) → Φ} {l : Λ} {B : ℝ × N.Slice → FormSpace}
    (hB : N.bundle.cylinder.IsConnection B) :
    ((N.family Λ).problem C).equation (l, B) = 0 ↔ N.term.IsSolutionOn univ B :=
  ⟨fun h => ⟨hB, fun t _ y => (equation_family_eq_zero_iff hB l (t, y)).1 (congrFun h _)⟩,
    fun h => funext fun p => (equation_family_eq_zero_iff hB l p).2
      (h.selfDualCurvature_add p.1 (mem_univ _) p.2)⟩

/-- **Trajectories are solutions** on the cylinder with the given limits. -/
theorem pathForm_mem_solutions (hE : finrank ℝ E = 3)
    (h : N.term.IsTrajectory X.1 Y.1 A) : ((), pathForm A) ∈
      ((N.family Unit).problem fun _ _ => ()).solutions
        {z | z.2 ∈ N.cylinder.between (fun _ => ⟦X⟧) fun _ => ⟦Y⟧} := by
  have hA := h.isFlowLine.isConnectionPath.isConnection_pathForm
  have h1 : ∃ C, ∀ p, ‖pathForm A p‖ ≤ C := by
    obtain ⟨δ, hδ, h1⟩ := h.exists_orderSize_sub_left_le hE
    obtain ⟨C, hC⟩ := h1 0
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
      X.2.1.1.continuous_norm.continuousOn
    refine ⟨C + D, fun p => ?_⟩
    have h2 := (hC p).trans (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le)
        (le_max_right _ _)))))
    rw [MetricBundle.orderSize_zero, enorm_eq_nnnorm, ENNReal.coe_le_coe] at h2
    rw [norm_pathForm]
    have h3 := hD p.2 (mem_univ _)
    rw [norm_norm] at h3
    exact (norm_le_norm_sub_add _ (X.1 p.2)).trans (add_le_add h2 h3)
  refine ⟨⟨⟨hA, h1⟩, (equation_family_eq_zero_iff_isSolutionOn hA).2 ⟨hA, fun t _ y i =>
    h.isFlowLine.selfDualCurvature_add_eq_zero (mem_univ t) y i⟩, rfl⟩, ?_⟩
  show pathForm A ∈ N.cylinder.between (fun _ => ⟦X⟧) fun _ => ⟦Y⟧
  rw [QuaternionBundle.Cobordism.between]
  convert pathForm_mem_withLimits hE h using 3 with k
  rcases k with k | k <;> rfl

end FurtherProofs.Orbifold.SliceDatum
