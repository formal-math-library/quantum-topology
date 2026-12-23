/-
Surfaces in the four-ball that correspond under a diffeomorphism are isotopic in the slab.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Ball.BottomOrientation
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Ball.SlabEmbedding

/-!
# Isotopy in the slab from a diffeomorphism of the ball

Let the surfaces in the ball of two connected cobordisms from a nonempty link to the empty link
correspond under a diffeomorphism of the ball that fixes the sphere.  In the half-space, the ball
less the pole, both surfaces are the ends of isotopies of the cobordisms that scale the heights.
So the cobordisms are isotopic relative to the boundary.

## Main result

* `FurtherProofs.HaydenSundberg.isIsotopicRelBoundary_of_diffeomorph`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, E3) E3 n} {M : Knot.Link 𝓘(ℝ, E3) E3 0}

/-- A cobordism to the empty link lies below the height `1`. -/
theorem snd_mem_Ico_of_mem_surface (C : Knot.LinkCobordism L M) {p : E3 × ℝ} (hp : p ∈ C.surface) :
    p.2 ∈ Ico 0 1 := by
  obtain ⟨hc, h0, h1⟩ := hp
  obtain ⟨ε, hε, ht⟩ := C.top'
  refine ⟨h0, lt_of_le_of_ne h1 fun h => ?_⟩
  obtain ⟨i, -⟩ := mem_iUnion.1 (((ht p.2 (by linarith)).1 p.1).1 hc)
  exact i.elim0

/-- **Isotopy from a diffeomorphism of the ball.**  Connected cobordisms to the empty link whose
surfaces in the ball correspond under a diffeomorphism that fixes the sphere are isotopic. -/
theorem isIsotopicRelBoundary_of_diffeomorph {C C' : Knot.LinkCobordism L M}
    (hC : IsPreconnected C.surface) (hL : L.carrier.Nonempty) (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (hs : ∀ x, ‖x‖ = 1 → Φ x = x) (hB : Φ '' closedBall 0 1 = closedBall 0 1)
    (hΦ : Φ '' C.ballSurface = C'.ballSurface) : C.toSlab.IsIsotopicRelBoundary C'.toSlab := by
  obtain ⟨f, hf, hf0, hfi, hfd, hfu, hfe⟩ := exists_slabEmbedding Φ hs hB
  obtain ⟨g, hg, hg0, hgi, hgd, hgu, hge⟩ := exists_slabEmbedding (Diffeomorph.refl (𝓡 4) E4 ∞)
    (fun _ _ => rfl) (image_id _)
  obtain ⟨c₁, hc₁, h₁⟩ := exists_supportedFamily_of_slab hf hf0 hfi hfd hfu C.isCompact'
    fun p hp => snd_mem_Ico_of_mem_surface C hp
  obtain ⟨c₂, hc₂, h₂⟩ := exists_supportedFamily_of_slab hg hg0 hgi hgd hgu C'.isCompact'
    fun p hp => snd_mem_Ico_of_mem_surface C' hp
  obtain ⟨Θ, hΘ, hΘ0, hΘu, hΘf⟩ := h₁ (min c₁ c₂) (lt_min hc₁ hc₂) (min_le_left _ _)
  obtain ⟨Ψ, hΨ, hΨ0, hΨu, hΨg⟩ := h₂ (min c₁ c₂) (lt_min hc₁ hc₂) (min_le_right _ _)
  obtain ⟨Ψ', hΨ', hinv⟩ := hΨ.exists_inverse
  -- from the first cobordism to the half-space and back to the second one
  have hG := hΨ'.comp hΘ
  obtain ⟨G', hG', hGinv⟩ := hG.exists_inverse
  set G : ℝ → E3 × ℝ → E3 × ℝ := fun t x => Ψ' t (Θ t x) with hGdef
  have hG0 : ∀ s x, G s (x, 0) = (x, 0) := fun s x => by
    have h := (hinv s (x, 0)).1
    rw [hΨ0] at h
    simp only [hGdef, hΘ0, h]
  have hGu : ∀ s p, 0 ≤ (G s p).2 ↔ 0 ≤ p.2 := fun s p => by
    rw [← hΨu s, ← hΘu s p, (hinv s (Θ s p)).2]
  have hkey : ∀ p ∈ C.surface, ∀ q ∈ C'.surface, Φ (Knot.slabToBall p) = Knot.slabToBall q →
      G 1 p = q := fun p hp q hq h => by
    have h1 : Θ 1 p = Ψ 1 q := by
      rw [hΘf p hp, hΨg q hq, hfe p (snd_mem_Ico_of_mem_surface C hp), h,
        hge q (snd_mem_Ico_of_mem_surface C' hq)]
      rfl
    simp only [hGdef, h1, (hinv 1 q).1]
  have hmaps : MapsTo (G 1) C.surface C'.surface := fun p hp => by
    obtain ⟨q, hq, h⟩ := hΦ.subset ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hkey p hp q hq h.symm]
    exact hq
  refine ⟨fun s => ⟨G s, G' s, fun x => (hGinv s x).1, fun x => (hGinv s x).2⟩, hG.1, hG'.1,
    Equiv.ext hG.2.1, fun s x => ⟨hG0 s x, hG.eq_of_notMem s (lt_irrefl (1 : ℝ))⟩, fun s p => ?_,
    hmaps.image_subset.antisymm fun q hq => ?_, fun p u v h => ?_⟩
  · by_cases hp : p.2 < 1
    · have h1 : (G s p).2 < 1 := hG.mapsTo s hp
      exact ⟨fun h => ⟨(hGu s p).1 h.1, hp.le⟩, fun h => ⟨(hGu s p).2 h.1, h1.le⟩⟩
    · exact iff_of_eq (congrArg (fun q : E3 × ℝ => q.2 ∈ Icc (0 : ℝ) 1) (hG.eq_of_notMem s hp))
  · obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := hΦ.superset ⟨q, hq, rfl⟩
    exact ⟨p, hp, hkey p hp q hq h⟩
  · exact isPositiveFrame_of_bottom hC hL (hG.contDiff 1) (fun p => (hG.bijective_fderiv 1 p).1)
      (hG0 1) (fun p hp => (hGu 1 p).2 hp.1) hmaps h

end FurtherProofs.HaydenSundberg

end
