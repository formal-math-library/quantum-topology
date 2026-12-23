/-
Primitives of closed forms on small chart balls in a parallel frame.
-/
import Canon.Lemmas.Gauge.TorsionExistence.Chase
import Canon.Lemmas.Manifold.DifferentialForm.ChartBallPrimitive
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Divergence.ChartField

/-!
# Primitives on small balls

A closed real form of positive degree on the preimage of a ball under a chart is exact there, by
the Poincaré lemma in the ball.  In a parallel frame the same follows for the covariant derivative
of a connection, so every neighbourhood of a point contains an open neighbourhood on which the
forms annihilated by the covariant derivative have primitives.

## Main definitions and results

* `Gauge.IsPrimitiveSet A V`: forms of positive degree annihilated by the covariant derivative on
  `V` are covariant derivatives on `V`.
* `Gauge.HasLocalFrames.exists_isPrimitiveSet`: there are arbitrarily small such sets.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set Metric IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}

variable (A) in
/-- Every form of positive degree on the set with values in the Lie algebra that the covariant
derivative annihilates is the covariant derivative of such a form on the set. -/
def IsPrimitiveSet (V : Set M) : Prop :=
  ∀ (p : ℕ) (η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸), IsLieForm G V η →
    (∀ x ∈ V, A.covariantExtDeriv η x = 0) →
      ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
        IsLieForm G V θ ∧ ∀ x ∈ V, A.covariantExtDeriv θ x = η x

variable [FiniteDimensional ℝ 𝔸]

/-- In a parallel frame a chart ball is a set with primitives. -/
theorem IsParallelFrameOn.isPrimitiveSet_chartBall {U : Set M} {e : Fin r → M → 𝔸}
    (h : IsParallelFrameOn A B U e) {x₀ : M} {c : E} {ρ : ℝ}
    (hρ : ball c ρ ⊆ (extChartAt I x₀).target)
    (hVU : (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ ⊆ U) :
    IsPrimitiveSet A ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ) := by
  set V := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ with hV
  have hVo : IsOpen V := by
    rw [hV, extChartAt_source]
    exact isOpen_extChartAt_preimage x₀ isOpen_ball
  have h' := h.mono hVU
  intro p η hη hd
  have hd' : ∀ i, ∀ x ∈ V, Manifold.extDeriv I (frameCoord B (e i) η) x = 0 := fun i x hx =>
    h'.extDeriv_frameCoord_eq_zero hVo hx (fun y hy => (hη y hy).2)
      ((hη x hx).1.differentiableWithinAt (by simp)) (hd x hx) i
  have key : ∀ i, ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      (∀ x ∈ V, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x θ) (range I)
        (extChartAt I x x)) ∧
      ∀ x ∈ V, Manifold.extDeriv I θ x = frameCoord B (e i) η x := fun i =>
    exists_real_primitive_on_chartBall hρ
      (fun x hx => h'.contDiffWithinAt_frameCoord hx i (hη x hx).1) (hd' i)
  choose θ hθ using key
  refine ⟨∑ i, (1 : ℝ) • frameMul (e i) (θ i), isLieForm_sum _ fun i _ =>
    (h'.isLieForm_frameMul i Subset.rfl (hθ i).1).smul _, fun x hx => ?_⟩
  rw [covariantExtDeriv_sum_smul_apply _ _
    (fun i _ => h'.isLieForm_frameMul i Subset.rfl (hθ i).1) hx,
    ← h'.sum_frameMul_frameCoord hx (hη x hx).2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_smul, h'.covariantExtDeriv_frameMul i hx
    (((hθ i).1 x hx).differentiableWithinAt (by simp))]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [frameMul_apply, frameMul_apply, (hθ i).2 x hx]

/-- **Small sets with primitives.**  With local frames every neighbourhood of a point contains
an open neighbourhood of the point with primitives. -/
theorem HasLocalFrames.exists_isPrimitiveSet (hA : HasLocalFrames A B r) {x : M} {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPrimitiveSet A V := by
  obtain ⟨U', hU'o, hxU', e, he⟩ := hA x
  have h1 : (extChartAt I x).symm ⁻¹' (U ∩ U') ∈ 𝓝 (extChartAt I x x) := by
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact Filter.inter_mem hU (hU'o.mem_nhds hxU')
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1
    ((Manifold.isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x)))
  have hsub : (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) ρ ⊆
      U ∩ U' := fun y hy => by
    have h2 := (hρ hy.2).1
    rwa [mem_preimage, (extChartAt I x).left_inv hy.1] at h2
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) ρ, ?_,
    ⟨mem_extChartAt_source x, mem_ball_self hρ0⟩, hsub.trans inter_subset_left,
    he.isPrimitiveSet_chartBall (fun z hz => (hρ hz).2) (hsub.trans inter_subset_right)⟩
  rw [extChartAt_source]
  exact isOpen_extChartAt_preimage x isOpen_ball

end

end Gauge
