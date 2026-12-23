/-
Sections which are combinations of solutions of a linear equation off a closed set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize

/-!
# Combinations of solutions of a linear equation

Off a closed set let a bounded function solve a linear equation of first order with smooth
coefficients.  Then the sections which depend linearly on it, with smooth coefficients, have bounded
covariant derivatives of all orders near the set.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_le_of_equation`
-/

open Set Manifold Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {x : M} {S : Set M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ν : M → W} {K : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {u : M → V}
  {Q : M → W →L[ℝ] V}

/-- Sections which depend linearly on a bounded function are bounded. -/
private theorem exists_enorm_le_of_equation (hν : ∀ᶠ z in 𝓝 x, z ∉ S → ‖ν z‖ ≤ K)
    (hQ : ContinuousAt Q x) (hu : ∀ᶠ z in 𝓝 x, z ∉ S → F.read k u z = Q z (ν z)) :
    ∃ C : ℝ≥0, ∀ᶠ z in 𝓝 x, z ∉ S → ‖u z‖ₑ ≤ C := by
  refine ⟨((‖Q x‖ + 1) * |K|).toNNReal, ?_⟩
  filter_upwards [hν, hu, hQ.norm.eventually (gt_mem_nhds (lt_add_one ‖Q x‖))] with z h1 h2 h3 hz
  rw [← ofReal_norm, ← (F.turn k z).norm_map]
  refine ENNReal.ofReal_le_ofReal ((congrArg norm (h2 hz)).trans_le ?_)
  exact (Q z).le_of_opNorm_le_of_le h3.le ((h1 hz).trans (le_abs_self K))

/-- **Combinations of solutions of a linear equation** have bounded derivatives. -/
theorem exists_orderSize_le_of_equation [CompleteSpace E] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ V] (hS : IsClosed S) (hk : x ∈ T.source k) {Θ : Fin n → M → W →L[ℝ] W}
    (hΘ : ∀ i, ContMDiffAt I 𝓘(ℝ, W →L[ℝ] W) ∞ (Θ i) x)
    (hν : ∀ᶠ z in 𝓝 x, z ∉ S → ‖ν z‖ ≤ K ∧ MDifferentiableAt I 𝓘(ℝ, W) ν z ∧
      ∀ i, frameDeriv (T.gauge k) i ν z = Θ i z (ν z))
    (hQ : ContMDiffAt I 𝓘(ℝ, W →L[ℝ] V) ∞ Q x)
    (hu : ∀ᶠ z in 𝓝 x, z ∉ S → F.read k u z = Q z (ν z)) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ z in 𝓝 x, z ∉ S → F.orderSize m u z ≤ C := by
  induction m generalizing V with
  | zero => exact exists_enorm_le_of_equation (hν.mono fun z h hz => (h hz).1) hQ.continuousAt hu
  | succ m ih =>
    obtain ⟨B, hB⟩ :=
      exists_enorm_le_of_equation (hν.mono fun z h hz => (h hz).1) hQ.continuousAt hu
    let Q' : M → W →L[ℝ] PiLp 2 fun _ : Fin n => V := fun z =>
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L .pi fun i =>
        frameDeriv (T.gauge k) i Q z + Q z ∘L Θ i z + F.gaugeForm k i z ∘L Q z
    have hQ' : ContMDiffAt I 𝓘(ℝ, W →L[ℝ] PiLp 2 fun _ : Fin n => V) ∞ Q' x := by
      refine contMDiffAt_clm_of_apply fun w => (PiLp.contDiff_toLp (p := 2)).contMDiff.contMDiffAt
        |>.comp x (contMDiffAt_pi_space.2 fun i => ?_)
      have h1 := contMDiffAt_frameDeriv
        ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i) hQ
      exact ((h1.add (hQ.clm_comp (hΘ i))).add ((F.contMDiffAt_gaugeForm hk i).clm_comp hQ)
        ).clm_apply contMDiffAt_const
    have h1 : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ, W →L[ℝ] V) 1 Q z :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hQ.of_le (by simp))
    have h2 : ∀ᶠ z in 𝓝 x, z ∉ S → F.forms.read k (F.gradient u) z = Q' z (ν z) := by
      filter_upwards [hν, hu.eventually_nhds, h1, (T.isOpen_source k).mem_nhds hk]
        with z h2 h3 h4 h5 hz
      obtain ⟨-, h6, h7⟩ := h2 hz
      have h8 : F.read k u =ᶠ[𝓝 z] fun y => Q y (ν y) := by
        filter_upwards [h3, hS.isOpen_compl.mem_nhds hz] with y hy hyS using hy hyS
      have h9 := h4.mdifferentiableAt one_ne_zero
      refine PiLp.ext fun i => (forms_read_gradient h5 ((isDiffAt_iff h5).2
        ((h9.clm_apply h6).congr_of_eventuallyEq h8)) i).trans ?_
      have h10 := frameDeriv_fun_bilin (T.gauge k) i (ContinuousLinearMap.id ℝ (W →L[ℝ] V)) h9 h6
      rw [show frameDeriv (T.gauge k) i (F.read k u) z = _ from congrArg
        (fun A : TangentSpace I z →L[ℝ] V => A (T.gauge k i z)) h8.mfderiv_eq, h8.eq_of_nhds]
      refine (congrArg (· + _) h10).trans ?_
      rw [h7]
      rfl
    obtain ⟨C, hC⟩ := ih hQ' h2
    refine ⟨B + C, ?_⟩
    filter_upwards [hB, hC] with z h3 h4 hz
    rw [orderSize_succ, ENNReal.coe_add]
    exact add_le_add (h3 hz) (h4 hz)

end FurtherProofs.InstantonKnot.MetricBundle
