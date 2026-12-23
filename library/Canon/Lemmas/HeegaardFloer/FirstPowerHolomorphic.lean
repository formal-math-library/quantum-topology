/-
Holomorphic maps of the plane into the first power of the Riemann sphere.
-/
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Tactic

/-!
# Holomorphic maps into the first power of the sphere

## Main results

* `HeegaardFloer.FirstPower.holomorphicAt_of_chart`: a map that is holomorphic in the charts of
  the sphere is smooth with complex linear differential.
-/

namespace HeegaardFloer.FirstPower

open Canon.Models.RiemannSphereOnePoint

open scoped Manifold ContDiff Topology

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface FirstPower.chartedSpace

/-- A map of the plane into the first power of the sphere that reads as a holomorphic function in
the chart at its value is smooth at the point and its derivative commutes with multiplication by
`i`. -/
theorem holomorphicAt_of_chart {g : ℂ → Fin 1 → OnePoint ℂ} {G : ℂ → ℂ} {ζ : ℂ}
    (hg : ContinuousAt g ζ) (hG : ContDiffAt ℂ ω G ζ)
    (he : (fun c => chartAt ℂ (g ζ 0) (g c 0)) =ᶠ[𝓝 ζ] G) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ g ζ ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) g ζ Complex.I =
        Complex.I • (show Fin 1 → ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) g ζ (1 : ℂ)) := by
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ζ g =ᶠ[𝓝 ζ] fun c (_ : Fin 1) => G c := by
    filter_upwards [he] with c hc
    funext k
    rw [Subsingleton.elim k 0]
    exact hc
  have hGd : ContDiffAt ℝ ∞ (fun c (_ : Fin 1) => G c) ζ :=
    contDiffAt_pi.2 fun _ => (hG.restrict_scalars ℝ).of_le le_top
  have hC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ g ζ := by
    rw [contMDiffAt_iff]
    refine ⟨hg, ?_⟩
    simpa [writtenInExtChartAt, chartAt_self_eq] using
      (hGd.congr_of_eventuallyEq hw).contDiffWithinAt
  refine ⟨hC, ?_⟩
  have hd : HasFDerivAt (fun c (_ : Fin 1) => G c)
      (ContinuousLinearMap.pi fun _ : Fin 1 => (fderiv ℂ G ζ).restrictScalars ℝ) ζ :=
    hasFDerivAt_pi.2 fun _ => ((hG.differentiableAt (by simp)).hasFDerivAt).restrictScalars ℝ
  have hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) g ζ
      (ContinuousLinearMap.pi fun _ : Fin 1 => (fderiv ℂ G ζ).restrictScalars ℝ) :=
    ⟨hg, by
      have := (hd.congr_of_eventuallyEq hw).hasFDerivWithinAt (s := Set.univ)
      rw [modelWithCornersSelf_coe, Set.range_id, extChartAt_model_space_eq_id]
      exact this⟩
  rw [hm.mfderiv]
  funext k
  show fderiv ℂ G ζ Complex.I = Complex.I * fderiv ℂ G ζ 1
  rw [← smul_eq_mul Complex.I, ← map_smul, smul_eq_mul, mul_one]

end HeegaardFloer.FirstPower
