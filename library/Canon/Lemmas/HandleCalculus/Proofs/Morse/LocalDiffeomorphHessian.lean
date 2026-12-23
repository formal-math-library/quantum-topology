/-
Critical points and Hessians under local diffeomorphisms.
-/
import Canon.Bridge.Proofs.Sutured.InteriorMorseTransfer
import Canon.Lemmas.Analysis.SecondDerivative

/-!
# Critical points and Hessians under local diffeomorphisms

Let `φ` be a local diffeomorphism at `x`, and `g` a real function near `φ x`.

## Main results

* `Canon.isCriticalPoint_comp_localDiffeomorph_iff`: `x` is critical for `g ∘ φ` if and only if
  `φ x` is critical for `g`.
* `Canon.chartHessian_comp_localDiffeomorph`: at an interior critical point the Hessian of
  `g ∘ φ`, read in the preferred charts, is that of `g` on the images of the vectors.
-/

open scoped Manifold ContDiff Topology
open Filter Set

namespace Canon

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {φ : M → N} {g : N → ℝ} {x : M}

/-- **Critical points under a local diffeomorphism.** -/
theorem isCriticalPoint_comp_localDiffeomorph_iff (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (φ x)) :
    IsCriticalPoint I (g ∘ φ) x ↔ IsCriticalPoint J g (φ x) := by
  have hd := hφ.mdifferentiableAt (by simp)
  unfold IsCriticalPoint
  rw [mfderiv_comp x hg hd, ← hφ.mfderivToContinuousLinearEquiv_coe (by simp)]
  refine ⟨fun h => ⟨hg, ContinuousLinearMap.ext fun w => ?_⟩, fun h => ⟨hg.comp x hd, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective w
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (g (φ x)) => L v) h.2
  · rw [h.2]
    exact ContinuousLinearMap.zero_comp _

/-- **The Hessian at a critical point under a local diffeomorphism.** -/
theorem chartHessian_comp_localDiffeomorph (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hx : J.IsInteriorPoint (φ x)) (hg : ContMDiffAt J 𝓘(ℝ, ℝ) 2 g (φ x))
    (hc : IsCriticalPoint J g (φ x)) (u v : E) :
    chartHessian I (g ∘ φ) x u v =
      chartHessian J g (φ x) (mfderiv I J φ x u) (mfderiv I J φ x v) := by
  have hI : range I ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 ((hφ.isInteriorPoint_iff (by simp)).2 hx)
  have hJ : range J ∈ 𝓝 (extChartAt J (φ x) (φ x)) := mem_interior_iff_mem_nhds.1 hx
  let ψ : E → E' := extChartAt J (φ x) ∘ φ ∘ (extChartAt I x).symm
  let G : E' → ℝ := g ∘ (extChartAt J (φ x)).symm
  have hψx : ψ (extChartAt I x x) = extChartAt J (φ x) (φ x) :=
    congrArg (fun y => extChartAt J (φ x) (φ y)) (extChartAt_to_inv x)
  have hψ : ContDiffAt ℝ 2 ψ (extChartAt I x x) :=
    (contMDiffAt_iff.1 (hφ.contMDiffAt.of_le (by norm_cast))).2.contDiffAt hI
  have hG : ContDiffAt ℝ 2 G (ψ (extChartAt I x x)) := by
    rw [hψx]
    exact (contMDiffAt_iff.1 hg).2.contDiffAt hJ
  have h0 : fderiv ℝ G (ψ (extChartAt I x x)) = 0 := by
    rw [hψx, ← fderivWithin_of_mem_nhds hJ]
    exact hc.1.mfderiv.symm.trans hc.2
  have hd : fderiv ℝ ψ (extChartAt I x x) = mfderiv I J φ x :=
    (fderivWithin_of_mem_nhds hI).symm.trans (hφ.mdifferentiableAt (by simp)).mfderiv.symm
  have heq : (g ∘ φ) ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)] G ∘ ψ := by
    have h1 : Tendsto (φ ∘ (extChartAt I x).symm) (𝓝 (extChartAt I x x)) (𝓝 (φ x)) := by
      have h2 := (continuousAt_extChartAt_symm (I := I) x).tendsto
      rw [extChartAt_to_inv] at h2
      exact hφ.contMDiffAt.continuousAt.tendsto.comp h2
    filter_upwards [h1.eventually (extChartAt_source_mem_nhds (I := J) (φ x))] with z hz
    exact congrArg g ((extChartAt J (φ x)).left_inv hz).symm
  rw [chartHessian, chartHessian, heq.fderiv.fderiv_eq,
    SecondDerivative.fderiv_fderiv_comp hψ hG h0, hd, hψx]
  rfl

end Canon
