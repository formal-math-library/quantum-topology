/-
Critical values of holomorphic functions.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CommonZeros
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Critical values of holomorphic functions are locally constant

If a holomorphic function of several variables took another value than `f z₀` at critical points
arbitrarily near `z₀`, it would take all values near `f z₀` at critical points, against the theorem
of Morse and Sard.

## Main results

* `FurtherTheory.eventually_eq_of_fderiv_eq_zero`
-/

open Filter Topology

namespace FurtherTheory

/-- **Critical values are locally constant.** Near a point a holomorphic function takes at its
critical points only the value at this point. -/
theorem eventually_eq_of_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → ℂ} {z₀ : E} (hf : AnalyticAt ℂ f z₀) :
    ∀ᶠ z in 𝓝 z₀, fderiv ℂ f z = 0 → f z = f z₀ := by
  by_contra hcon
  have := FiniteDimensional.complete ℂ E
  set A := {z | AnalyticAt ℂ f z}
  have hA : IsOpen A := isOpen_analyticAt ℂ f
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let g : (Fin (Module.finrank ℂ E) → ℂ) × ℂ → E := fun p => z₀ + e.symm p.1
  have hg : Differentiable ℂ g := by fun_prop
  let F : Option (Fin (Module.finrank ℂ E) → ℂ) → (Fin (Module.finrank ℂ E) → ℂ) × ℂ → ℂ :=
    fun o p => o.elim (f (g p) - f z₀ - p.2) fun v => fderiv ℂ f (g p) (e.symm v)
  have hF : ∀ o, DifferentiableOn ℂ (F o) (g ⁻¹' A) := fun o p hp => by
    have h1 : AnalyticAt ℂ f (g p) := hp
    cases o
    · exact (((h1.differentiableAt.comp p (hg p)).sub_const _).sub
        differentiableAt_snd).differentiableWithinAt
    · exact ((h1.fderiv.differentiableAt.comp p (hg p)).clm_apply
        (differentiableAt_const _)).differentiableWithinAt
  have hfr : ∃ᶠ p in 𝓝 (0 : (Fin (Module.finrank ℂ E) → ℂ) × ℂ), p.2 ≠ 0 ∧ ∀ o, F o p = 0 := by
    have hc : Tendsto (fun z => (e (z - z₀), f z - f z₀)) (𝓝 z₀) (𝓝 0) := by
      have h1 : ContinuousAt (fun z => (e (z - z₀), f z - f z₀)) z₀ :=
        ContinuousAt.prodMk (by fun_prop) (hf.continuousAt.sub continuousAt_const)
      have h2 := h1.tendsto
      rwa [sub_self, sub_self, map_zero] at h2
    refine hc.frequently ((not_eventually.1 hcon).mono fun z hz => ?_)
    push Not at hz
    refine ⟨sub_ne_zero.2 hz.2, fun o => ?_⟩
    cases o <;> simp [F, g, hz.1]
  have hev := eventually_exists_common_zero _ rfl (hA.preimage hg.continuous)
    (by simpa [g, A] using hf) hF hfr
  have hsard := FloerAnalysis.MorseSard.dense_compl_image_not_surjective_fderiv (F := ℂ)
    (r := Module.finrank ℝ E + 1) (by omega) (by omega) hA
    ((show AnalyticOnNhd ℂ f A from fun z hz => hz).analyticOn.contDiffOn
      hA.uniqueDiffOn |>.restrict_scalars ℝ)
  have himg : ∀ᶠ c in 𝓝 (f z₀), c ∈ f '' {z | z ∈ A ∧ ¬ Function.Surjective (fderiv ℝ f z)} := by
    have hs : Tendsto (fun c => c - f z₀) (𝓝 (f z₀)) (𝓝 0) := by
      simpa using (continuous_sub_right (f z₀)).tendsto (f z₀)
    filter_upwards [hs.eventually hev] with c ⟨x, hx, hxF⟩
    refine ⟨g (x, c - f z₀), ⟨hx, ?_⟩, ?_⟩
    · have h1 : fderiv ℂ f (g (x, c - f z₀)) = 0 :=
        ContinuousLinearMap.ext fun v => by simpa [F] using hxF (some (e v))
      rw [(show AnalyticAt ℂ f _ from hx).differentiableAt.fderiv_restrictScalars ℝ, h1]
      exact fun h => by
        obtain ⟨v, hv⟩ := h 1
        simp at hv
    · have h1 : f (g (x, c - f z₀)) - f z₀ - (c - f z₀) = 0 := hxF none
      linear_combination h1
  obtain ⟨c, hc, hc'⟩ := hsard.inter_nhds_nonempty himg
  exact hc hc'

end FurtherTheory
