/-
The times at which the orbits of a flow meet a level.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Hitting times of a flow

Where a smooth function grows along a smooth flow, the orbits near a given one meet its level at
times that depend smoothly on the orbit.

## Main result

* `FurtherProofs.ContactClass.exists_contMDiffAt_time`: the time near one point.
-/

open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Near a point whose orbit crosses the level `c` upwards at the time `t` the orbits meet the level
at times that depend smoothly on the point. -/
theorem exists_contMDiffAt_time {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => Θ p.1 p.2)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} {x : M} {t : ℝ}
    (h : f (Θ t x) = c) (hpos : 0 < deriv (fun s => f (Θ s x)) t) :
    ∃ τ : M → ℝ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ τ x ∧ τ x = t ∧
      ∀ᶠ y in 𝓝 x, f (Θ (τ y) y) = c := by
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => f (Θ p.1 p.2) :=
    hf.comp hΘ
  set φ := extChartAt 𝓘(ℝ, E) x
  let G : E × ℝ → ℝ := fun p => f (Θ p.2 (φ.symm p.1))
  have hφ : φ.symm (φ x) = x := extChartAt_to_inv x
  have hG : ContDiffAt ℝ ∞ G (φ x, t) := by
    refine ContMDiffAt.contDiffAt (hF.contMDiffAt.comp (φ x, t)
      (ContMDiffAt.prodMk contDiff_snd.contMDiff.contMDiffAt
        (ContMDiffAt.comp (φ x, t) (g := φ.symm) (f := Prod.fst) ?_
          contDiff_fst.contMDiff.contMDiffAt)))
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt
      (show _ ∈ 𝓝 (φ x) from extChartAt_target_mem_nhds x)
  have hinv : (fderiv ℝ G (φ x, t) ∘L .inr ℝ E ℝ).IsInvertible := by
    have h1 : HasFDerivAt (fun s => G (φ x, s)) (fderiv ℝ G (φ x, t) ∘L .inr ℝ E ℝ) t :=
      (hG.differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right (φ x) t)
    have h2 : (fderiv ℝ G (φ x, t) ∘L .inr ℝ E ℝ) 1 ≠ 0 := by
      have h3 : (fun s => G (φ x, s)) = fun s => f (Θ s x) := by simp only [G, hφ]
      rw [← h3, h1.hasDerivAt.deriv] at hpos
      exact hpos.ne'
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h2), ?_⟩
    ext
    simp
  refine ⟨fun y => hG.implicitFunction (by simp) hinv (φ y),
    (hG.contDiffAt_implicitFunction (by simp) hinv).contMDiffAt.comp x contMDiffAt_extChartAt,
    hG.implicitFunction_apply_self (by simp) hinv, ?_⟩
  have hev : ∀ᶠ e in 𝓝 (φ x), G (e, hG.implicitFunction (by simp) hinv e) = G (φ x, t) :=
    hG.eventually_apply_implicitFunction (by simp) hinv
  filter_upwards [(continuousAt_extChartAt x).eventually hev,
    extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x] with y hy hy'
  simp only [G, hφ, h] at hy
  rwa [φ.left_inv hy'] at hy

end FurtherProofs.ContactClass
