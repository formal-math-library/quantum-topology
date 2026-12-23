/-
Difference quotients of smooth families of functions on a manifold.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Difference quotients of smooth families

Let `f (s, x)` be smooth for real `s` and `x` in a manifold.  By Hadamard's lemma the difference
quotient `(f (s, x) - f (0, x)) / s` extends smoothly to `s = 0`.

## Main results

* `FurtherProofs.MonopoleKnot.contMDiff_integral`: integrals over the unit interval are smooth.
* `FurtherProofs.MonopoleKnot.exists_quotient`: the difference quotient.
-/

open Set MeasureTheory Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {V : Type u}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The integral over the unit interval of a smooth family of functions is smooth. -/
theorem contMDiff_integral {f : M × ℝ → V} (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ f) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x => ∫ t in (0 : ℝ)..1, f (x, t) := by
  intro x₀
  set φ := extChartAt I x₀
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hmap : ContMDiffOn 𝓘(ℝ, E × ℝ) (I.prod 𝓘(ℝ)) ∞ (fun q : E × ℝ => (φ.symm q.1, q.2))
      (φ.target ×ˢ univ) :=
    ((contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.contMDiff.contMDiffOn
      fun q hq => hq.1).prodMk contDiff_snd.contMDiff.contMDiffOn
  have hint := ParametricInterval.contDiffOn_integral (a := 0) (b := 1) hT
    (f := fun q : E × ℝ => f (φ.symm q.1, q.2))
    (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hmap))
  have hs : (chartAt H x₀).source ∈ nhds x₀ :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source _ x₀)
  refine ((hint.contMDiffOn.comp (contMDiffOn_extChartAt (x := x₀)) fun x hx =>
    φ.map_source (by rwa [extChartAt_source])).congr fun x hx => ?_).contMDiffAt hs
  have h : φ.symm (φ x) = x := φ.left_inv (by rwa [extChartAt_source])
  exact intervalIntegral.integral_congr fun t _ => (congrArg (fun y => f (y, t)) h).symm

/-- **Hadamard's lemma** for smooth families. -/
theorem exists_quotient [CompleteSpace V] {f : ℝ × M → V}
    (hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ f) : ∃ g : ℝ × M → V,
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ g ∧ ∀ s x, f (s, x) = f (0, x) + s • g (s, x) := by
  set d : ℝ × M → V := fun p => fderiv ℝ (fun s => f (s, p.2)) p.1 1
  have hd : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ d := by
    have h := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
      (hf.contMDiffOn (s := univ ×ˢ univ))
    rw [univ_prod_univ, contMDiffOn_univ] at h
    exact h.clm_apply contMDiff_const
  have hm : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞
      fun q : (ℝ × M) × ℝ => (q.1.1 * q.2, q.1.2) :=
    ((contMDiff_fst.comp contMDiff_fst).smul contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  refine ⟨_, contMDiff_integral (hd.comp hm), fun s x => ?_⟩
  have hx : ContDiff ℝ ∞ fun s => f (s, x) :=
    (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hc : Continuous fun s => d (s, x) := hd.continuous.comp (Continuous.prodMk_left x)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => (hx.differentiable (by simp) t).hasDerivAt)
    (f' := fun t => d (t, x)) (hc.intervalIntegrable _ _)
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => d (t, x)) s
  rw [mul_zero, mul_one, h1] at h2
  exact eq_add_of_sub_eq' h2.symm

end FurtherProofs.MonopoleKnot
