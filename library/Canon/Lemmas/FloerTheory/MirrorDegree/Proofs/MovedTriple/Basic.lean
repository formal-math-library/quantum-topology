/-
Moved curves cross with the same signs.
-/
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Reparametrisation
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Surface.DiscType

/-!
# Moved curves cross with the same signs

## Main results

* `FloerTheory.MirrorDegree.crossingSign_moved`: Moved curves cross with the same signs.
* `FloerTheory.MirrorDegree.algebraicIntersection_moved`: Moved curves have the same intersection
  number.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FloerTheory.MirrorDegree

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {n : ℕ}

section Exact

variable (g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

variable {g} (hg : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det)
include hg

omit [RiemannSurface S] [RiemannSurface S'] in
/-- Moved curves cross with the same signs. -/
theorem crossingSign_moved {γ δ : Circle → S} (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) {s t : Circle} (hst : γ s = δ t) :
    crossingSign (g ∘ γ) (g ∘ δ) s t = crossingSign γ δ s t := by
  have key : ∀ (L : ℂ →L[ℝ] ℂ) (u v : ℂ), 0 < L.det →
      (SignType.sign (conj (L u) * L v).im : ℤ) = SignType.sign (conj u * v).im :=
    fun L u v hL => by rw [MOV.im_conj_mul_apply, sign_mul, sign_pos hL, one_mul]
  unfold crossingSign
  rw [MOV.velocity_comp hγ g.contMDiff, MOV.velocity_comp hδ g.contMDiff, hst]
  exact key (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (δ t) : ℂ →L[ℝ] ℂ) (velocity γ s) (velocity δ t) (hg _)

omit [RiemannSurface S] [RiemannSurface S'] in
/-- Moved curves have the same intersection number. -/
theorem algebraicIntersection_moved {γ δ : Circle → S} (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) :
    algebraicIntersection (g ∘ γ) (g ∘ δ) = algebraicIntersection γ δ := by
  unfold algebraicIntersection
  have hset : {p : Circle × Circle | (g ∘ γ) p.1 = (g ∘ δ) p.2} =
      {p : Circle × Circle | γ p.1 = δ p.2} :=
    Set.ext fun p => ⟨fun h => g.injective h, fun h => congrArg g h⟩
  rw [hset]
  exact finsum_mem_congr rfl fun p hp => crossingSign_moved hg hγ hδ hp

end Exact

end FloerTheory.MirrorDegree

end
