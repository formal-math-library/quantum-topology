/-
Two manifolds with the same image in a Hermitian space.
-/
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.AmbientMaps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Naturality

/-!
# Manifolds with the same image

Two embeddings onto one Kähler submanifold differ by a diffeomorphism, which carries tamed
structures to tamed structures.

## Main results

* `SeidelSmith.exists_model`
* `SeidelSmith.IsTamedStructure.exists_model`
-/

open Set HeegaardFloer EmbeddedKahler HeegaardFloer.NearlySymmetricTransport
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M M' : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  [TopologicalSpace M'] [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M']
  {ι : M → E} {ι' : M' → E}

/-- **Tamed structures on one manifold** are carried to every other one with the same image, for
every two-form `Ω`. -/
theorem exists_model (hι : IsKahlerEmbedding (d := d) ι) (hι' : IsKahlerEmbedding (d := d) ι')
    (hr : range ι = range ι') {K' : Set M'} (hK' : IsCompact K')
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'} (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hstd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K', J' s p = complexStructure M' p) {Ω : E → E → E → ℝ}
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M') (v : Fin d → ℂ), v ≠ 0 →
      0 < Ω (ι' p) (differentialAt ι' p v) (differentialAt ι' p (J' s p v))) :
    ∃ (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
      (K : Set M), (∀ p, ι' (e p) = ι p) ∧ IsCompact K ∧ IntertwinesOn e univ J J' ∧
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M) (v : Fin d → ℂ),
          v ≠ 0 → 0 < Ω (ι p) (differentialAt ι p v) (differentialAt ι p (J s p v))) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, J s p = complexStructure M p := by
  obtain ⟨e, he⟩ := exists_diffeomorph_restriction hι hι' contDiff_id contDiff_id
    (fun _ h => hr ▸ h) (fun _ h => hr.symm ▸ h) (fun _ => rfl) fun _ => rfl
  have hJ : ModuliTransport.Intertwines e (transport e.symm J') J' :=
    (intertwines_transport e.symm J').symm
  have hD : ∀ (p : M) (v : Fin d → ℂ), differentialAt ι' (e p)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e p v) = differentialAt ι p v := fun p v => by
    have h := mfderiv_comp p ((hι'.1.contMDiff (e p)).mdifferentiableAt (by simp))
      (e.mdifferentiable (by simp) p)
    rw [show ι' ∘ e = ι from funext he] at h
    exact (ContinuousLinearMap.ext_iff.1 h v).symm
  have hJD : ∀ s (p : M) (v : Fin d → ℂ), differentialAt ι' (e p)
      (J' s (e p) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e p v)) =
        differentialAt ι p (transport e.symm J' s p v) := fun s p v =>
    (congrArg (differentialAt ι' (e p)) (hJ s p v).symm).trans (hD p _)
  refine ⟨e, transport e.symm J', e ⁻¹' K', he, e.toHomeomorph.isCompact_preimage.2 hK',
    fun s _ p _ v => (hJ s p v).symm, ModuliTransport.isAlmostComplexPath_of_intertwines
      (intertwines_transport e.symm J') hJ', fun s hs p v hv => ?_, fun s hs p hp =>
        ContinuousLinearMap.ext fun v => ?_⟩
  · exact (hpos s hs (e p) _ fun h => hv (ModuliTransport.mfderiv_injective e p
      (h.trans (map_zero _).symm))).trans_eq (congr (congrArg₂ Ω (he p) (hD p v)) (hJD s p v))
  · refine injective_mfderiv_of_isKahlerEmbedding hι p ((hJD s p v).symm.trans ?_)
    rw [hstd s hs (e p) hp]
    exact (hι'.2.2 (e p) _).trans ((congrArg (Complex.I • ·) (hD p v)).trans (hι.2.2 p v).symm)

/-- **Structures that the flat form tames** are tamed on every other manifold with the same
image. -/
theorem IsTamedStructure.exists_model (hι : IsKahlerEmbedding (d := d) ι)
    (hι' : IsKahlerEmbedding (d := d) ι') (hr : range ι = range ι') {K' : Set M'}
    (hK' : IsCompact K') {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'}
    (hJ' : IsTamedStructure ι' K' J') :
    ∃ (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
      (K : Set M), (∀ p, ι' (e p) = ι p) ∧ IsCompact K ∧ IsTamedStructure ι K J ∧
        IntertwinesOn e univ J J' :=
  let ⟨e, J, K, he, hK, hJJ', hJ, hpos, hstd⟩ := SeidelSmith.exists_model hι hι' hr hK'
    hJ'.isAlmostComplexPath hJ'.eq_complexStructure (Ω := fun _ => symplecticForm) hJ'.pos
  ⟨e, J, K, he, hK, ⟨hJ, hpos, hstd⟩, hJJ'⟩

end SeidelSmith
