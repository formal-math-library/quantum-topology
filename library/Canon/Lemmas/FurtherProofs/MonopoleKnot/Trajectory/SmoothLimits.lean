/-
Smooth convergence of sections is convergence in every order of the scale.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Solutions

/-!
# Smooth limits of sections

On a closed three-manifold, sections that converge uniformly with all derivatives converge in all
Sobolev norms, and so in every order of the scale of an elliptic operator.

## Main results

* `FurtherProofs.MonopoleKnot.tendsto_jetNorm`: the Sobolev norms.
* `FurtherProofs.MonopoleKnot.IsJetScale.tendsto_embed`: the orders of the scale.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter UniformSpace
open FarTopology.InstantonClosed (FrameFields meanNorm jetNorm meanNorm_le_mul)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open MonopoleFloer (TendsSmoothly iteratedFrameDeriv)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Functions that tend to zero smoothly do so in all Sobolev norms. -/
theorem tendsto_jetNorm {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ℝ} {f : ℝ → Y → V}
    (h : TendsSmoothly e l f 0) (m : ℕ) : Tendsto (fun t => jetNorm e m (f t)) l (𝓝 0) := by
  have h0 {f : ℝ → Y → V} (h : TendsSmoothly e l f 0) :
      Tendsto (fun t => meanNorm e (f t)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hK : 0 ≤ meanNorm e fun _ : Y => (1 : ℝ) := ENNReal.toReal_nonneg
    filter_upwards [h [] (ε / (meanNorm e (fun _ : Y => (1 : ℝ)) + 1)) (by positivity)] with t ht
    have h1 := meanNorm_le_mul he (f := f t) (g := fun _ => (1 : ℝ)) continuous_const
      (C := ε / (meanNorm e (fun _ : Y => (1 : ℝ)) + 1)) (by positivity) fun y => by
        simpa [iteratedFrameDeriv] using (ht y).le
    have h2 : 0 ≤ meanNorm e (f t) := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
    refine h1.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  induction m generalizing f with
  | zero => exact h0 h
  | succ m ih =>
    have h1 (i : Fin 3) : TendsSmoothly e l (fun t => frameDeriv e i (f t)) 0 := fun w ε hε => by
      have h2 : frameDeriv e i (0 : Y → V) = 0 := funext fun y => frameDeriv_fun_const e i 0 y
      simpa [iteratedFrameDeriv, h2] using h (w ++ [i]) ε hε
    have h2 := (h0 h).add (tendsto_finsetSum Finset.univ fun i _ => ih (h1 i))
    rwa [Finset.sum_const_zero, add_zero] at h2

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- **Smooth convergence** is convergence in every order. -/
theorem IsJetScale.tendsto_embed {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    {T : Module.End ℝ (FrameFields e.isFrame P)} {hT : SolvableOperator T} (h : IsJetScale hT)
    {l : Filter ℝ} {p : ℝ → FrameFields e.isFrame P} {x : FrameFields e.isFrame P}
    (hp : TendsSmoothly e.toFun l (fun t => ⇑(p t)) ⇑x) (n : ℕ) :
    Tendsto (fun t => hT.embed n (p t)) l (𝓝 (hT.embed n x)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_embed_le n
  have h1 : TendsSmoothly e.toFun l (fun t => ⇑(p t - x)) 0 := fun w ε hε => by
    refine (hp w ε hε).mono fun t ht y => ?_
    have h2 := congrFun (foldr_frameDeriv_sub e.isFrame (p t).contMDiff x.contMDiff w) y
    have h3 := congrFun (foldr_frameDeriv_sub e.isFrame x.contMDiff x.contMDiff w) y
    rw [sub_self, Pi.sub_apply, sub_self] at h3
    rw [iteratedFrameDeriv, iteratedFrameDeriv, h3, sub_zero]
    exact (congrArg norm h2).trans_lt (ht y)
  have h2 := (tendsto_jetNorm e.isFrame h1 n).const_mul C
  rw [mul_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by rw [← map_sub]; exact hC _) h2

end FurtherProofs.MonopoleKnot
