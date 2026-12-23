/-
The curvature term of the cylinder over a round three-manifold.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.CylinderRiemann
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.RoundFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PositiveTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder

/-!
# The curvature term of a round cylinder

On the cylinder over a three-manifold of constant curvature one the curvature term in the formula of
Weitzenböck is minus four times the square of the self-dual form.

## Main result

* `GaugeAnalysis.EmptyWebValue.hasPositiveTerm_roundMetric`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold GaugeAnalysis.EmptyWebFlat FurtherProofs FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.Orbifold.Official (metricFrame)

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

/-- The curvature of a round cylinder. -/
private def roundCurvature (i j m l : Fin 4) : ℤ :=
  if i = 0 ∨ j = 0 then 0 else
    (if m = i then 1 else 0) * (if j = l then 1 else 0) -
      (if m = j then 1 else 0) * (if i = l then 1 else 0)

private theorem sum_inner_round {p : FormSpace} {r : Fin 4 → Fin 4 → FormSpace}
    (hr : ∀ j i m, r j i m = ∑ l, (roundCurvature j i m l : ℝ) • p l +
      ∑ l, (roundCurvature j i l 0 : ℝ) • valueSymbol ℍ[ℝ] l p m) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] j)) p,
      (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)) (r j i)⟫ =
        -(4 * ∑ m : Fin 3, ‖p m.succ‖ ^ 2) := by
  rw [sum_inner_adjoint_eq]
  · simp [Fin.sum_univ_succ, PropertyP.selfDual, roundCurvature, hr,
      valueSymbol_apply, symbolMatrix, PiLp.inner_apply,
      inner_add_right, real_inner_smul_right]
    ring
  · intro i j
    have h : ∀ i j, roundCurvature i j = -roundCurvature j i := by decide +kernel
    ext m : 1
    rw [PiLp.neg_apply, hr, hr, h i j]
    simp [add_comm]

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 3}

/-- **The curvature term of a round cylinder.** -/
theorem hasPositiveTerm_of_riemann (h : ∀ k, ∀ y ∈ T.source k, ∀ i j m l, T.riemann k i j y m l =
    (if m = i then 1 else 0) * (if j = l then 1 else 0) -
      (if m = j then 1 else 0) * (if i = l then 1 else 0)) : T.cylinder.HasPositiveTerm 4 := by
  intro p w
  have hk := T.cylinder.mem_source_index p
  set k := T.cylinder.index p
  set V := MetricBundle.trivial T.cylinder ℍ[ℝ]
  set q := V.values.turn k p w with hq
  have hR (i j m l : Fin 4) : T.cylinder.riemann k i j p m l = roundCurvature i j m l := by
    rw [T.cylinder_riemann hk]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.cases ?_
      (fun l => ?_) l) m) j) i
    · simp [roundCurvature]
    · simp [roundCurvature]
    · simp [roundCurvature, (Fin.succ_ne_zero _).symm]
    · simp [roundCurvature, Fin.succ_ne_zero]
    · simp [roundCurvature, Fin.succ_ne_zero, h k p.2 hk]
  have hr (j i m : Fin 4) : V.values.gaugeCurvature k j i p q m =
      ∑ l, (roundCurvature j i m l : ℝ) • q l +
        ∑ l, (roundCurvature j i l 0 : ℝ) • valueSymbol ℍ[ℝ] l q m := by
    rw [MetricBundle.values_gaugeCurvature_apply _ hk, PiLp.add_apply,
      MetricBundle.forms_gaugeCurvature_apply _ hk, MetricBundle.gaugeCurvature_trivial hk,
      zero_add, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [hR, PiLp.smul_apply]
  have h0 : ‖q 0‖ = ‖w 0‖ := by
    have h1 := V.isParallel_values_proj.turn hk w
    simp only [PiLp.projₗ_apply] at h1
    rw [hq, ← h1, LinearIsometryEquiv.norm_map]
  have h1 : ‖q‖ ^ 2 = ‖w‖ ^ 2 := by rw [hq, LinearIsometryEquiv.norm_map]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3), h0,
    Fin.sum_univ_succ (n := 3)] at h1
  have h2 (m : Fin 3) : PropertyP.selfDual (V.curvatureMap · · p) m = 0 := by
    simp [V, PropertyP.selfDual, MetricBundle.curvatureMap_trivial]
  rw [V.sum_inner_values_eq hk, sum_inner_round hr, add_left_cancel h1]
  simp [h2]

end Frames

variable {r : ℝ} {hr : 0 < r}

/-- **The curvature term of the round metric** on the bifold of the empty web. -/
theorem hasPositiveTerm_roundMetric (ho : (flatAtlas hr).IsOriented) :
    (metricFrame (roundMetric hr) ho convex_band).cylinder.cover.HasPositiveTerm 4 :=
  hasPositiveTerm_of_riemann fun k _ hy => riemann_roundMetric ho k hy

end GaugeAnalysis.EmptyWebValue

end
