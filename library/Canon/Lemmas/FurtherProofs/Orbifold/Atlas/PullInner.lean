/-
Inner products which are pulled back along functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inner products of derivatives

The derivative of a function with values in an inner product space pulls the inner product back to
the tangent spaces.  Complex functions with the same squares give the same form, also at their
zeros.

## Main definition

* `FurtherProofs.Orbifold.pullInner`: the form.

## Main results

* `FurtherProofs.Orbifold.contMDiffAt_pullInner`: it is smooth.
* `FurtherProofs.Orbifold.pullInner_eq_of_sq`: functions with the same squares.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : N → V} {y : N}

/-- The inner product of the derivatives of a function. -/
def pullInner (I : ModelWithCorners ℝ E H) (f : N → V) (y : N) :
    LinearMap.BilinForm ℝ (TangentSpace I y) :=
  (innerₗ V).compl₁₂ (mvfderiv I f y).toLinearMap (mvfderiv I f y).toLinearMap

theorem pullInner_comm (u v : TangentSpace I y) : pullInner I f y u v = pullInner I f y v u :=
  real_inner_comm _ _

theorem pullInner_self (v : TangentSpace I y) :
    pullInner I f y v v = ‖mvfderiv I f y v‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- **The form is smooth.** -/
theorem contMDiffAt_pullInner [IsManifold I ∞ N] {ι : Type*} {X : ι → (y : N) → TangentSpace I y}
    (hX : ∀ i, ContMDiffAt I I.tangent ∞ (fun y => (⟨y, X i y⟩ : TangentBundle I N)) y)
    (hf : ContMDiffAt I 𝓘(ℝ, V) ∞ f y) (i j : ι) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => pullInner I f z (X i z) (X j z)) y :=
  (contDiff_inner (𝕜 := ℝ)).contMDiff.contMDiffAt.comp y
    ((InstantonKnot.contMDiffAt_frameDeriv (hX i) hf).prodMk_space
      (InstantonKnot.contMDiffAt_frameDeriv (hX j) hf))

theorem pullInner_comp {φ : N' → N} {z : N'} (hf : MDifferentiableAt I 𝓘(ℝ, V) f (φ z))
    (hφ : MDifferentiableAt I' I φ z) (u v : TangentSpace I' z) :
    pullInner I' (f ∘ φ) z u v =
      pullInner I f (φ z) (mfderiv I' I φ z u) (mfderiv I' I φ z v) := by
  have h1 (u : TangentSpace I' z) :
      mvfderiv I' (f ∘ φ) z u = mvfderiv I f (φ z) (mfderiv I' I φ z u) :=
    congrArg (fun L : TangentSpace I' z →L[ℝ] V => L u) (mfderiv_comp z hf hφ)
  exact congrArg₂ (fun a b : V => ⟪a, b⟫) (h1 u) (h1 v)

theorem pullInner_congr {f' : N → V} (h : f =ᶠ[𝓝 y] f') : pullInner I f y = pullInner I f' y :=
  congrArg (fun L : TangentSpace I y →L[ℝ] V => (innerₗ V).compl₁₂ L.toLinearMap L.toLinearMap)
    h.mfderiv_eq

/-- Curves with the same squares have the same speed. -/
private theorem norm_eq_of_hasDerivAt_of_sq {φ ψ : ℝ → ℂ} {a b : ℂ} (hφ : HasDerivAt φ a 0)
    (hψ : HasDerivAt ψ b 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ^ 2 = ψ t ^ 2) : ‖a‖ = ‖b‖ := by
  have hn {z w : ℂ} (h : z ^ 2 = w ^ 2) : ‖z‖ = ‖w‖ := by
    have h1 := congrArg norm h
    rwa [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h1
  by_cases h0 : φ 0 = 0
  · have h1 : ψ 0 = 0 := by
      have h2 := h.self_of_nhds
      rw [h0, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff] at h2
      exact h2
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 hφ).norm
    have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 hψ).norm
    refine tendsto_nhds_unique h2 (h3.congr' ?_)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    rw [zero_add, h0, h1, sub_zero, sub_zero, norm_smul, norm_smul, hn ht]
  · have h1 := (hφ.pow 2).unique ((hψ.pow 2).congr_of_eventuallyEq h)
    have h2 := congrArg norm h1
    simp only [norm_mul, norm_pow, hn h.self_of_nhds] at h2
    refine mul_left_cancel₀ (mul_ne_zero (by simp) (pow_ne_zero _ ?_)) h2
    rwa [← hn h.self_of_nhds, norm_ne_zero_iff]

variable [I.Boundaryless] {w w' : N → ℂ}

/-- Functions with the same squares have derivatives of the same length. -/
private theorem norm_mvfderiv_eq_of_sq (hw : MDifferentiableAt I 𝓘(ℝ, ℂ) w y)
    (hw' : MDifferentiableAt I 𝓘(ℝ, ℂ) w' y) (h : ∀ᶠ z in 𝓝 y, w z ^ 2 = w' z ^ 2)
    (v : TangentSpace I y) : ‖mvfderiv I w y v‖ = ‖mvfderiv I w' y v‖ := by
  change E at v
  have hc : HasDerivAt (fun t : ℝ => extChartAt I y y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (extChartAt I y y)
  have hd {w : N → ℂ} (hw : MDifferentiableAt I 𝓘(ℝ, ℂ) w y) :
      HasDerivAt (fun t : ℝ => w ((extChartAt I y).symm (extChartAt I y y + t • v)))
        (mvfderiv I w y v) 0 := by
    have h1 : HasFDerivAt (w ∘ (extChartAt I y).symm) (mfderiv I 𝓘(ℝ, ℂ) w y : E →L[ℝ] ℂ)
        (extChartAt I y y) := by
      have h2 := hw.hasMFDerivAt.2
      rw [I.range_eq_univ] at h2
      exact hasFDerivWithinAt_univ.1 h2
    rw [← add_zero (extChartAt I y y), ← zero_smul ℝ v] at h1
    exact h1.comp_hasDerivAt (0 : ℝ) hc
  refine norm_eq_of_hasDerivAt_of_sq (hd hw) (hd hw') ?_
  have h1 : Tendsto (fun t : ℝ => (extChartAt I y).symm (extChartAt I y y + t • v)) (𝓝 0)
      (𝓝 y) := by
    have h2 := continuousAt_extChartAt_symm (I := I) y
    rw [ContinuousAt, extChartAt_to_inv] at h2
    refine h2.comp ?_
    have h3 := hc.continuousAt.tendsto
    rwa [zero_smul, add_zero] at h3
  exact h1.eventually h

/-- **Functions with the same squares** give the same form. -/
theorem pullInner_eq_of_sq (hw : MDifferentiableAt I 𝓘(ℝ, ℂ) w y)
    (hw' : MDifferentiableAt I 𝓘(ℝ, ℂ) w' y) (h : ∀ᶠ z in 𝓝 y, w z ^ 2 = w' z ^ 2) :
    pullInner I w y = pullInner I w' y := by
  refine LinearMap.ext₂ fun u v => ?_
  have h1 := norm_mvfderiv_eq_of_sq hw hw' h
  show ⟪mvfderiv I w y u, mvfderiv I w y v⟫ = ⟪mvfderiv I w' y u, mvfderiv I w' y v⟫
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add, h1,
    h1, h1, map_add,
    ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]

end FurtherProofs.Orbifold
