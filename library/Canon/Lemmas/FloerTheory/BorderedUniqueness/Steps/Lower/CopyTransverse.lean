/-
Parallel copies of a band's middle circle near it keep transversality.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Levels
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Copies near a middle circle

When the middle circle of a band crosses a closed curve transversely, so do its copies at small
heights.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_transverse_copy`: the copies.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- **Copies at small heights stay transverse** to a closed curve. -/
theorem eventually_transverse_copy {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G) {α : ℝ → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α) (hαp : Periodic α (2 * π))
    (h : ∀ σ θ, α σ = G (θ, 0) →
      signedArea (curveVelocity α σ) (curveVelocity (fun u => G (u, 0)) θ) ≠ 0) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ σ θ, α σ = G (θ, η) →
      signedArea (curveVelocity α σ) (curveVelocity (fun u => G (u, η)) θ) ≠ 0 := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have key : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) →
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, p), α z.2.1 = G (z.2.2, z.1) →
        signedArea (curveVelocity α z.2.1) (curveVelocity (fun u => G (u, z.1)) z.2.2) ≠ 0 :=
    fun p _ => FarFloer.Signs.eventually_transverse_graph hG hα (g := fun w : ℝ × ℝ => w.1)
      (g' := fun _ => 0) (z₀ := 0) (σ₀ := p.1) (θ₀ := p.2)
      (Eventually.of_forall fun w => hasDerivAt_const w.2 w.1) continuousAt_fst continuousAt_const
      (by simp) (h p.1 p.2)
  have hev := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (P := fun (η : ℝ) (p : ℝ × ℝ) => α p.1 = G (p.2, η) →
      signedArea (curveVelocity α p.1) (curveVelocity (fun u => G (u, η)) p.2) ≠ 0) key
  filter_upwards [hev] with η hη σ θ hmeet harea
  obtain ⟨σ', hσ', θ', hθ', hmeet', harea'⟩ := FarFloer.Signs.exists_tangency_mem_Icc hα hαp
    (γ := fun u => G (u, η)) (hG.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff)
    (fun u => hG.periodic u η) hmeet harea
  exact hη (σ', θ') ⟨hσ', hθ'⟩ hmeet' harea'

end FloerTheory.BorderedUniqueness.Lower

end
