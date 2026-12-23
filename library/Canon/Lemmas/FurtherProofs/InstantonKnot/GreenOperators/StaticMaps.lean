/-
Bounded operators on square integrable paths which act on each value by one map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TimeCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceSquare
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Static maps of paths

## Main result

* `FurtherProofs.InstantonKnot.exists_eq_compLpL`: operators which take products of functions of
  the time with vectors to such products.
-/

open scoped ContDiff RealInnerProductSpace
open MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Times

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (H) in
/-- The products of the function `θ` of the time with fixed vectors. -/
private def timesVector (θ : SquarePaths ℝ) : H →L[ℝ] SquarePaths H :=
  (ContinuousLinearMap.compLpL₂ 2 volume (ContinuousLinearMap.lsmul ℝ ℝ).flip).flip θ

private theorem coeFn_timesVector (θ : SquarePaths ℝ) (v : H) :
    timesVector H θ v =ᵐ[volume] fun t => θ t • v :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).flip v : ℝ →L[ℝ] H).coeFn_compLpL (p := 2) θ

private theorem inner_timesVector (θ : SquarePaths ℝ) (v w : H) :
    ⟪timesVector H θ v, timesVector H θ w⟫ = ‖θ‖ ^ 2 * ⟪v, w⟫ := by
  rw [L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timesVector θ v, coeFn_timesVector θ w] with t h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs]
  ring

end Times

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **Static maps.** A bounded operator on square integrable paths acts on each value by one map, if
it takes products of functions of the time with vectors to such products. -/
theorem exists_eq_compLpL {N : SquarePaths H →L[ℝ] SquarePaths H'} {D : Set H} (hD : Dense D)
    (h : ∀ v ∈ D, ∃ w : H', ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∀ x : SquarePaths H, (x =ᵐ[volume] fun t => θ t • v) → N x =ᵐ[volume] fun t => θ t • w) :
    ∃ N₀ : H →L[ℝ] H', N = N₀.compLpL 2 volume := by
  let θ : ContDiffBump (0 : ℝ) := default
  have hθ : MemLp θ 2 (volume : Measure ℝ) := θ.continuous.memLp_of_hasCompactSupport
    θ.hasCompactSupport
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : SquarePaths ℝ, θ₀ =ᵐ[volume] θ := ⟨hθ.toLp _, hθ.coeFn_toLp⟩
  have h0 : ‖θ₀‖ ≠ 0 := norm_ne_zero_iff.2 fun h1 => by
    have h2 : (θ : ℝ → ℝ) =ᵐ[volume] 0 := hθ₀.symm.trans (h1 ▸ Lp.coeFn_zero _ _ _)
    have h3 := θ.continuous.ae_eq_iff_eq volume continuous_zero |>.1 h2
    have h4 := congrFun h3 0
    rw [θ.one_of_mem_closedBall (Metric.mem_closedBall_self θ.rIn_pos.le)] at h4
    exact one_ne_zero h4
  let N₀ : H →L[ℝ] H' := (‖θ₀‖ ^ 2)⁻¹ •
    ContinuousLinearMap.adjoint (timesVector H' θ₀) ∘L N ∘L timesVector H θ₀
  have h1 {v : H} {w : H'} (hN : N (timesVector H θ₀ v) =ᵐ[volume] fun t => θ t • w) :
      N₀ v = w := by
    have h2 : N (timesVector H θ₀ v) = timesVector H' θ₀ w := Lp.ext <| hN.trans <| by
      filter_upwards [hθ₀, coeFn_timesVector θ₀ w] with t h3 h4
      rw [h4, h3]
    refine ext_inner_right ℝ fun z => ?_
    change ⟪(‖θ₀‖ ^ 2)⁻¹ • ContinuousLinearMap.adjoint (timesVector H' θ₀)
      (N (timesVector H θ₀ v)), z⟫ = _
    rw [h2, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, inner_timesVector,
      inv_mul_cancel_left₀ (pow_ne_zero 2 h0)]
  refine ⟨N₀, ?_⟩
  let E : Submodule ℝ (SquarePaths H) :=
    LinearMap.eqLocus N.toLinearMap (N₀.compLpL 2 volume).toLinearMap
  have h2 : DenseRange E.subtype := denseRange_of_smul hD fun φ hφ hφc v hv => by
    obtain ⟨w, hw⟩ := h v hv
    have h3 := h1 (hw θ θ.contDiff θ.hasCompactSupport _ (by
      filter_upwards [hθ₀, coeFn_timesVector θ₀ v] with t h3 h4
      rw [h4, h3]))
    have h4 : MemLp (fun t => φ t • v) 2 (volume : Measure ℝ) :=
      (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hφc.smul_right
    refine ⟨⟨h4.toLp _, Lp.ext ?_⟩, h4.coeFn_toLp⟩
    filter_upwards [hw φ hφ hφc _ h4.coeFn_toLp, N₀.coeFn_compLpL (p := 2) (h4.toLp _),
      h4.coeFn_toLp] with t h5 h6 h7
    refine h5.trans (Eq.trans ?_ h6.symm)
    rw [h7, map_smul, h3]
  exact ContinuousLinearMap.ext fun x => h2.induction_on x
    (isClosed_eq N.continuous (N₀.compLpL 2 volume).continuous) fun y => y.2

end FurtherProofs.InstantonKnot
