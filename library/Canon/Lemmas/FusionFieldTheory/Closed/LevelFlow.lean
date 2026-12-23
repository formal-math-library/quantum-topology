/-
A flow across a regular level in a Euclidean space.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A flow across a regular level

If the levels of a smooth function near a regular value are compact, a flow of the whole space
raises the function at unit speed near that level: the gradient divided by its squared length and
cut off away from the level.

## Main results

* `FusionFieldTheory.exists_levelFlow`: the flow.
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff Gradient Manifold

noncomputable section

namespace FusionFieldTheory

/-- **The flow across a regular level.** -/
theorem exists_levelFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact (f ⁻¹' Icc (c - δ₀) (c + δ₀))) (hc : ∀ x, f x = c → fderiv ℝ f x ≠ 0) :
    ∃ (δ : ℝ) (Θ : ℝ → E → E), 0 < δ ∧ δ < δ₀ ∧ ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ s x, |f x - c| < δ → |f x + s - c| < δ → f (Θ s x) = f x + s := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ₁, hδ₁, hδ₁₀, hreg⟩ :=
    Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hf.contMDiff hδ₀ hK
      fun x hx => by rw [mfderiv_eq_fderiv]; exact hc x hx
  let χ : ContDiffBump c := ⟨δ₁ / 2, δ₁, half_pos hδ₁, half_lt_self hδ₁⟩
  have hgrad : ContDiff ℝ ∞ (∇ f) :=
    (toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (by simp))
  have hne : ∀ x, |f x - c| ≤ δ₁ → (∇ f) x ≠ 0 := fun x hx h => hreg x hx (by
    rw [mfderiv_eq_fderiv]
    have h' : fderiv ℝ f x = 0 := by simpa [gradient] using h
    exact h')
  let v : E → E := fun x => (χ (f x) / ‖(∇ f) x‖ ^ 2) • (∇ f) x
  have hχ0 : ∀ x, δ₁ ≤ |f x - c| → χ (f x) = 0 := fun x hx =>
    χ.zero_of_le_dist (by rwa [Real.dist_eq])
  have hv : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.2 fun x => by
    rcases le_or_gt |f x - c| δ₁ with hx | hx
    · exact ((χ.contDiff.comp hf).contDiffAt.div (hgrad.norm_sq ℝ).contDiffAt
        (by have := hne x hx; positivity)).smul hgrad.contDiffAt
    · refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const
        ((hf.continuous.sub continuous_const).abs)).mem_nhds hx] with y hy
      simp [v, hχ0 y hy.le]
  have hsupp : HasCompactSupport v := HasCompactSupport.intro hK fun x hx => by
    have : δ₁ ≤ |f x - c| := not_lt.1 fun h => hx ⟨by linarith [(abs_lt.1 h).1],
      by linarith [(abs_lt.1 h).2]⟩
    simp [v, hχ0 x this]
  obtain ⟨Θ, hΘ, h0, hd, hadd, -⟩ := SmoothFlow.exists_contDiff_flow hv hsupp
  have hfv : ∀ x, fderiv ℝ f x (v x) = χ (f x) := fun x => by
    have h : fderiv ℝ f x ((∇ f) x) = ‖(∇ f) x‖ ^ 2 :=
      (toDual_symm_apply (𝕜 := ℝ)).symm.trans (real_inner_self_eq_norm_sq _)
    rcases le_or_gt |f x - c| δ₁ with hx | hx
    · have := hne x hx
      rw [map_smul, h, smul_eq_mul, div_mul_cancel₀ _ (by positivity)]
    · simp [v, hχ0 x hx.le]
  refine ⟨δ₁ / 2, Θ, half_pos hδ₁, by linarith, hΘ, h0, hadd, fun s x hx hxs => ?_⟩
  have hu : ∀ t, HasDerivAt (fun t => f (Θ t x)) (χ (f (Θ t x))) t := fun t => by
    rw [← hfv]
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (hd t x)
  have h := Manifold.eq_add_of_hasDerivAt_comp (c := c - δ₁ / 2) (d := c + δ₁ / 2) (r := s) hu
    (fun _ => χ.nonneg) (fun _ => χ.le_one)
    (fun y hy => χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(δ₁ / 2) ≤ y - c ∧ y - c ≤ δ₁ / 2
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  rw [h0] at h
  exact h ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩
    ⟨by linarith [(abs_lt.1 hxs).1], by linarith [(abs_lt.1 hxs).2]⟩

end FusionFieldTheory
