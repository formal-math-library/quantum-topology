/-
A kernel less one that is smooth across the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Forms
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ChartPairForm
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.KernelOn

/-!
# Differences of kernels

A kernel with a polar extension keeps it, with the same value on the face, when a kernel whose
reading is smooth across the diagonal is subtracted; smoothness off the diagonal and the pairing
with forms are linear in the kernel.

## Main results

* `Gauge.AxelrodSinger.HasPolarExtensionOn.sub`: the polar extension of the difference.
* `Gauge.AxelrodSinger.contDiffOn_kernelSectionForm_sub`: its smoothness.
* `Gauge.AxelrodSinger.kernelPairing_sub`: its pairing with a form.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {P : PrincipalBundle G M}
  {L₁ L₂ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The pairing with a form is linear in the kernel. -/
theorem kernelPairing_sub {k : ℕ}
    (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p q : P.E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing (fun a b => L₁ a b - L₂ a b) ψ p q ξ v w =
      kernelPairing L₁ ψ p q ξ v w - kernelPairing L₂ ψ p q ξ v w := by
  simp [kernelPairing, mul_sub, Finset.sum_sub_distrib]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The difference of two kernels is smooth where both are. -/
theorem contDiffOn_kernelSectionForm_sub {s t : M → P.E} {p₀ : M × M}
    {S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (h₁ : ContDiffOn ℝ ∞ (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
      ((𝓡 3).prod (𝓡 3)) p₀ (kernelSectionForm L₁ s t)) S)
    (h₂ : ContDiffOn ℝ ∞ (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
      ((𝓡 3).prod (𝓡 3)) p₀ (kernelSectionForm L₂ s t)) S) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
      ((𝓡 3).prod (𝓡 3)) p₀ (kernelSectionForm (fun a b => L₁ a b - L₂ a b) s t)) S :=
  (h₁.sub h₂).congr fun _ _ => rfl

/-- **A kernel less one that is smooth across the diagonal has the same polar extension on the
face.** -/
theorem HasPolarExtensionOn.sub {B : LinearMap.BilinForm ℝ E}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i p => τ p
      (EuclideanSpace.single i 1)) univ}
    {x₀ : M} {U V : Set M} {s : M → P.E} (h : HasPolarExtensionOn B hτ x₀ U V s L₁)
    (h₂ : ContDiffOn ℝ ∞ (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
      ((𝓡 3).prod (𝓡 3)) (x₀, x₀) (kernelSectionForm L₂ s s))
      {w | w.1 ∈ (extChartAt (𝓡 3) x₀).target ∧ w.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
        (extChartAt (𝓡 3) x₀).symm w.1 ∈ V ∧ (extChartAt (𝓡 3) x₀).symm w.2 ∈ U}) :
    HasPolarExtensionOn B hτ x₀ U V s (fun a b => L₁ a b - L₂ a b) := by
  intro ξ ζ
  obtain ⟨F, hF, hpull, hface⟩ := h ξ ζ
  let K : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
      (kernelComponent L₂ s ξ ζ) q
  have hread : ContDiffOn ℝ ∞ (Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) (x₀, x₀)
      (kernelComponent L₂ s ξ ζ))
      {w | w.1 ∈ (extChartAt (𝓡 3) x₀).target ∧ w.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
        (extChartAt (𝓡 3) x₀).symm w.1 ∈ V ∧ (extChartAt (𝓡 3) x₀).symm w.2 ∈ U} := by
    show ContDiffOn ℝ ∞ (Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) (x₀, x₀) fun z =>
      ((ContinuousLinearMap.apply ℝ ℝ ζ).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)).compContinuousAlternatingMap
          (kernelSectionForm L₂ s s z)) _
    rw [Manifold.formInChartB_comp_continuousLinearMap]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (E →L[ℝ] E →L[ℝ] ℝ) ℝ (Fin 2)
        _).contDiff.comp_contDiffOn h₂
  have hK : ContDiffOn ℝ ∞ K {q ∈ chartPairDomain x₀ U | (chartPair x₀ q).1 ∈ V} :=
    (contDiffOn_pullback_chartPair hread).mono fun q hq =>
      ⟨hq.1.1, hq.1.2.1, hq.1.1, hq.1.2.1, hq.2, hq.1.2.2.2.1⟩
  refine ⟨fun q => F q - K q, hF.sub hK, fun q hq hV hr => ?_, fun q hq hV h0 a b ha hb hb1 => ?_⟩
  · show F q - K q = _
    rw [hpull q hq hV hr]
    exact ContinuousAlternatingMap.ext fun v => rfl
  · show F q ![a, b] - K q ![a, b] = _
    rw [hface q hq hV h0 a b ha hb hb1]
    exact sub_eq_self.2 (pullback_chartPair_face hq.1 h0 hb hb1)

end Gauge.AxelrodSinger

end
