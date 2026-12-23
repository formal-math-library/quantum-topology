/-
Complex functions whose square roots are smooth after a quadratic change of the variable.
-/
import Canon.Lemmas.Manifold.SquareFactor

/-!
# Functions with smooth square roots over a branched cover

Let `G` be a smooth function of a real and a complex variable `w` with simple zeros at `w = 0`.  If
its square root is a smooth function of a square root of `w`, then `G` is `w` or its conjugate,
times a smooth function without zeros.

## Main result

* `FurtherProofs.WebHomology.exists_eq_mul_of_sq_eq`
-/

open scoped ContDiff Topology ComplexConjugate
open Filter

namespace FurtherProofs.WebHomology

/-- The derivative of a square root over the double cover is a square root of the derivative. -/
theorem fderiv_sq_eq {G r : ℝ × ℂ → ℂ} (hG : DifferentiableAt ℝ G 0)
    (hr : DifferentiableAt ℝ r 0) (h : ∀ᶠ p in 𝓝 0, r p ^ 2 = G (p.1, p.2 ^ 2)) (h0 : G 0 = 0)
    (c : ℂ) : fderiv ℝ r 0 (0, c) ^ 2 = fderiv ℝ G 0 (0, c ^ 2) := by
  have hr0 : r 0 = 0 := by
    have h1 := h.self_of_nhds
    rw [Prod.fst_zero, Prod.snd_zero, zero_pow two_ne_zero, Prod.mk_zero_zero, h0] at h1
    exact (pow_eq_zero_iff two_ne_zero).1 h1
  have key {f : ℝ × ℂ → ℂ} (hf : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0) (c : ℂ) :
      Tendsto (fun t : ℝ => t⁻¹ • f (0, t • c)) (𝓝[≠] 0) (𝓝 (fderiv ℝ f 0 (0, c))) := by
    have h1 := hf.hasFDerivAt.hasLineDerivAt (0, c)
    simpa [hasLineDerivAt_iff_tendsto_slope_zero, hf0] using h1
  have h1 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => pow_ne_zero 2 ht⟩
  have h2 : Tendsto (fun t : ℝ => ((0 : ℝ), t • c)) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique ((key hr hr0 c).pow 2) (((key hG h0 (c ^ 2)).comp h1).congr' ?_)
  filter_upwards [h2.eventually h] with t ht
  rw [Function.comp_apply, smul_pow, ht, smul_pow, inv_pow]

/-- **A function with smooth square roots** over the double cover branched at the zeros of `w` is a
multiple of `w` or of its conjugate. -/
theorem exists_eq_mul_of_sq_eq {G r : ℝ × ℂ → ℂ} (hG : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ G p)
    (hr : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ r p) (h : ∀ᶠ p in 𝓝 0, r p ^ 2 = G (p.1, p.2 ^ 2))
    (h0 : ∀ᶠ s in 𝓝 (0 : ℝ), G (s, 0) = 0)
    (hs : ∀ c, ∃ w : ℂ, fderiv ℝ G 0 (0, w) = c) :
    ∃ a : ℝ × ℂ → ℂ, (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ a p) ∧ a 0 ≠ 0 ∧
      ((∀ᶠ p in 𝓝 0, G p = a p * p.2) ∨ ∀ᶠ p in 𝓝 0, G p = a p * conj p.2) := by
  have hi : Function.Injective (fderiv ℝ G 0 ∘L .inr ℝ ℝ ℂ) :=
    LinearMap.injective_iff_surjective.2 hs
  obtain ⟨a, ha, hae⟩ := Manifold.exists_eq_mul_or_eq_mul_conj (p := 0) hG hr h fun c hc => by
    have h1 := fderiv_sq_eq (hG.self_of_nhds.differentiableAt (by simp))
      (hr.self_of_nhds.differentiableAt (by simp)) h h0.self_of_nhds c
    rw [← Prod.mk_zero_zero, hc, zero_pow two_ne_zero] at h1
    exact (pow_eq_zero_iff two_ne_zero).1 (hi (h1.symm.trans (map_zero _).symm))
  refine ⟨a, .of_forall fun p => ha.contDiffAt, fun h1 => ?_, hae⟩
  have key {q : ℝ × ℂ → ℂ} (hq : DifferentiableAt ℝ q 0) (hq0 : q 0 = 0)
      (h2 : ∀ᶠ p in 𝓝 0, G p = a p * q p) : False := by
    obtain ⟨w, hw⟩ := hs 1
    rw [(((ha.differentiable (by simp) 0).hasFDerivAt.mul hq.hasFDerivAt).congr_of_eventuallyEq
      h2).fderiv] at hw
    simp [h1, hq0] at hw
  exact hae.elim (key differentiableAt_snd rfl)
    (key (Complex.conjCLE.differentiableAt.comp _ differentiableAt_snd) (map_zero _))

end FurtherProofs.WebHomology
