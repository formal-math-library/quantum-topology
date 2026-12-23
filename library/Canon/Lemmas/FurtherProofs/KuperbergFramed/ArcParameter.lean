/-
The angle of a circle along an arc of it.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleChange

/-!
# The angle of a circle along an arc

A smooth arc on a circle that misses the base point and passes through no point twice is run through
by the circle itself: the angle of the circle is a smooth function of the parameter of the arc, with
a derivative of constant sign.

## Main results

* `IsBasedCircle.exists_arcParameter`: the angle of a circle along an arc.
-/

open Set
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- **The angle of a circle along an arc** off its base point is a smooth function of the parameter
of the arc, whose derivative has a constant sign. -/
theorem IsBasedCircle.exists_arcParameter {c : Circle → M} (hc : IsBasedCircle I c) {δ : ℝ → M}
    {r₀ r₁ : ℝ} (hr : r₀ < r₁) (hδ : ∀ r ∈ Ioo r₀ r₁, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ δ r ∧
      mfderiv 𝓘(ℝ, ℝ) I δ r (1 : ℝ) ≠ 0 ∧ δ r ∈ range c ∧ δ r ≠ c 1)
    (hinj : InjOn δ (Ioo r₀ r₁)) :
    ∃ (s : ℝ → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ∀ r ∈ Ioo r₀ r₁, s r ∈ Ioo 0 (2 * π) ∧
      c (Circle.exp (s r)) = δ r ∧ ContDiffAt ℝ ∞ s r ∧ 0 < ε * deriv s r := by
  -- the point of the unit circle and its angle
  choose! g hg using fun r hr => (hδ r hr).2.2.1
  have hgc : ContinuousOn g (Ioo r₀ r₁) := hc.isEmbedding.continuousOn_iff.2
    (ContinuousOn.congr (fun r hr => (hδ r hr).1.continuousAt.continuousWithinAt) hg)
  have hg1 : ∀ r ∈ Ioo r₀ r₁, g r ≠ 1 := fun r hr h => (hδ r hr).2.2.2 (by rw [← hg r hr, h])
  set s : ℝ → ℝ := fun r => Complex.arg (-(g r : ℂ)) + π
  have hs : ∀ r ∈ Ioo r₀ r₁, s r ∈ Ioo 0 (2 * π) := fun r hr =>
    ⟨by linarith [Complex.neg_pi_lt_arg (-(g r : ℂ))], by
      linarith [Jordan.arg_neg_lt_pi (hg1 r hr)]⟩
  have hcs : ∀ r ∈ Ioo r₀ r₁, c (Circle.exp (s r)) = δ r := fun r hr => by
    rw [show Circle.exp (s r) = g r from Jordan.exp_arg_neg_add_pi _, hg r hr]
  have hcont : ContinuousOn s (Ioo r₀ r₁) := fun r hr => by
    refine ContinuousWithinAt.add ?_ continuousWithinAt_const
    refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt
      (continuous_subtype_val.continuousAt.comp_continuousWithinAt (hgc r hr)).neg
    rw [Complex.mem_slitPlane_iff_arg]
    exact ⟨(Jordan.arg_neg_lt_pi (hg1 r hr)).ne, neg_ne_zero.2 (Circle.coe_ne_zero _)⟩
  -- the angle is smooth, and its derivative does not vanish
  have hsm : ∀ r ∈ Ioo r₀ r₁, ContDiffAt ℝ ∞ s r ∧ deriv s r ≠ 0 := fun r hr => by
    have hev : δ =ᶠ[𝓝 r] (fun τ : ℝ => c (Circle.exp τ)) ∘ s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with a ha using (hcs a ha).symm
    have h := contDiffAt_of_comp_eq hc.contMDiff.contMDiffAt (hδ r hr).1
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hr)) hev (hc.velocity_ne_zero _ (hs r hr))
    refine ⟨h, fun h0 => (hδ r hr).2.1 ?_⟩
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s r (1 : ℝ) = (0 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact h0
    rw [hev.mfderiv_eq, mfderiv_comp r (hc.contMDiff.mdifferentiableAt (by simp))
      (h.differentiableAt (by simp)).mdifferentiableAt]
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) I (fun τ : ℝ => c (Circle.exp τ)) (s r)) h1).trans
      (map_zero _)
  rcases hcont.strictMonoOn_of_injOn_Ioo hr fun a ha b hb hab =>
    hinj ha hb (by rw [← hcs a ha, ← hcs b hb, hab]) with hm | hm
  · refine ⟨s, 1, .inl rfl, fun r hr => ⟨hs r hr, hcs r hr, (hsm r hr).1, ?_⟩⟩
    have := hm.monotoneOn.derivWithin_nonneg (x := r)
    rw [derivWithin_of_isOpen isOpen_Ioo hr] at this
    rw [one_mul]
    exact this.lt_of_ne' (hsm r hr).2
  · refine ⟨s, -1, .inr rfl, fun r hr => ⟨hs r hr, hcs r hr, (hsm r hr).1, ?_⟩⟩
    have := hm.antitoneOn.derivWithin_nonpos (x := r)
    rw [derivWithin_of_isOpen isOpen_Ioo hr] at this
    rw [neg_one_mul, neg_pos]
    exact this.lt_of_ne (hsm r hr).2

end FurtherProofs.KuperbergFramed
