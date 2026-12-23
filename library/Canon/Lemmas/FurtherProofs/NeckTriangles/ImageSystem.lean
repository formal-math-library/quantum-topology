/-
Systems of circles of the torus and diffeomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle

/-!
# Images of systems of circles

Whether circles of the torus are the curves of a stabilised multi-diagram depends on their points
alone, and not on a diffeomorphism of the torus that fixes the disc at the puncture.

## Main results

* `FurtherProofs.NeckTriangles.isTorusSystem_of_image`.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- **Systems of circles are carried to such systems**: smoothly embedded circles of the torus are a
system when a diffeomorphism that fixes the disc at the puncture carries them to circles of one. -/
theorem isTorusSystem_of_image {m n : ℕ} {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    {ρ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (hρ : ∀ y ∈ (torusCoordinates.coord 0).source, ρ y = y) {δ' : Fin m → Circle → AngleTorus}
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ' i)) {e : Fin m → Fin n}
    (he : Injective e) (hr : ∀ i, ρ '' range (δ' i) = range (δ (e i))) : IsTorusSystem δ' := by
  have hemb₀ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ k) := fun k =>
    Grid.isSmoothEmbedding_of_velocity' (hδ.injective k) (hδ.contMDiff k) (hδ.velocity_ne_zero k)
  have hemb₁ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ρ ∘ δ' i) := fun i =>
    (hemb i).diffeomorph_comp ρ
  have hr' : ∀ i, range (ρ ∘ δ' i) = range (δ (e i)) := fun i => (range_comp _ _).trans (hr i)
  have hmem : ∀ i t, ρ (δ' i t) ∈ range (δ (e i)) := fun i t => hr i ▸ mem_image_of_mem _ ⟨t, rfl⟩
  have hpre : ∀ i, range (δ' i) = ρ ⁻¹' range (δ (e i)) := fun i => by
    rw [← hr i]
    exact (preimage_image_eq _ ρ.injective).symm
  have hv : ∀ i s, velocity (ρ ∘ δ' i) s =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ (δ' i s) (velocity (δ' i) s) := fun i s =>
    MOV.velocity_comp (hemb i).contMDiff ρ.contMDiff s
  have hv0 : ∀ i s, velocity (δ' i) s ≠ 0 := fun i s =>
    (Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => δ' i) (fun _ => hemb i)
      fun i j h => absurd (Subsingleton.elim i j) h).velocity_ne_zero 0 s
  refine ⟨fun i => (hemb i).contMDiff.comp contMDiff_circleExp,
    fun i => (hemb i).isEmbedding.injective,
    fun i s h => ?_, fun i t ht => ?_, fun i => ?_, fun i => ?_, fun i j hij s t hst h => ?_,
    fun i j l hij hjl hil => ?_⟩
  · exact hv0 i s h
  · obtain ⟨s, hs⟩ := hmem i t
    exact hδ.notMem (e i) s (hs ▸ (hρ _ ht).symm ▸ ht)
  · rw [hpre, ← preimage_compl]
    exact ρ.toHomeomorph.isPreconnected_preimage.2 (hδ.isPreconnected_compl (e i))
  · rw [hpre]
    exact (hδ.isClosed_range (e i)).preimage ρ.continuous
  · -- transversality depends on the points of the circles alone
    have h1 : ∀ s t, δ (e i) s = (ρ ∘ δ' j) t →
        (conj (velocity (δ (e i)) s) * velocity (ρ ∘ δ' j) t).im ≠ 0 := fun s t =>
      HS.transverse_of_range_eq (hemb₀ _) (hemb₀ _) (hemb₁ j) (hr' j)
        (hδ.transverse _ _ (he.ne hij))
    have hswap : ∀ a b : ℂ, (conj a * b).im ≠ 0 → (conj b * a).im ≠ 0 := fun a b hab => by
      have e : conj b * a = conj (conj a * b) := by simp [mul_comm]
      rw [e, Complex.conj_im]
      exact neg_ne_zero.2 hab
    have h2 := HS.transverse_of_range_eq (hemb₁ j) (hemb₀ (e i)) (hemb₁ i) (hr' i)
      (fun s t hst => hswap _ _ (h1 t s hst.symm)) (congrArg ρ hst.symm)
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ (δ' j t)
    have h3 : (conj (L (velocity (δ' j) t)) * L (velocity (δ' i) s)).im ≠ 0 := by
      rw [hv, hv, hst] at h2
      exact h2
    rw [MOV.im_conj_mul_apply] at h3
    exact hswap _ _ (right_ne_zero_of_mul h3) h
  · rw [hpre, hpre, hpre, ← preimage_inter, ← preimage_inter,
      hδ.no_triple_point _ _ _ (he.ne hij) (he.ne hjl) (he.ne hil), preimage_empty]

end FurtherProofs.NeckTriangles

end
