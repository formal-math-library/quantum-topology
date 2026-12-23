/-
The two discs of Hayden and Sundberg are topologically isotopic.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.BandStrip
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Plumbing.SurgeryExchange
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Plumbing.SurgeryStrips
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.StripCaps

/-!
# The two discs of Hayden and Sundberg

The knot of Hayden and Sundberg with its two straight bands is the knot of the plumbing model with
the middles of the tops of its two bands.  So each of the two discs is a compressed sheet of the
model, and these are the same up to a homeomorphism of the ball that fixes the sphere.

## Main results

* `FurtherProofs.HaydenSundberg.topologicallyIsotopicRelBoundary_of_model`
-/

open Metric Set Diagram Knot Knot.HaydenSundberg
open scoped Manifold

noncomputable section

namespace FurtherProofs.HaydenSundberg

open DiscPair Plumbing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A homeomorphism of space is one of the sphere. -/
private theorem exists_sphereMap (f : E3 ≃ₜ E3) :
    ∃ γ : S3 ≃ₜ S3, ∀ x, γ (stereoInv x) = stereoInv (f x) :=
  ⟨onePointHomeomorphSphere.symm.trans (f.onePointCongr.trans onePointHomeomorphSphere), fun x => by
    change onePointHomeomorphSphere (f.onePointCongr (onePointHomeomorphSphere.symm
      (onePointHomeomorphSphere (x : OnePoint E3)))) = _
    rw [onePointHomeomorphSphere.symm_apply_apply]
    rfl⟩

variable {F F₀ : Frame knotCode} {D D' : Set E4}

/-- One homeomorphism of the sphere extends to homeomorphisms that carry the discs of both bands to
compressed sheets `S` of the model, if these are strip surfaces. -/
private theorem exists_carries_ballPoint (hF₀ : HasSquareFace F₀) (h : E3 ≃ₜ ℂ × ℝ)
    (hK : h '' F₀.link.carrier = knot) (F : Frame knotCode) : ∃ β : S3 ≃ₜ S3,
      ∀ (i : Fin 2) (s : Set (ℂ × ℝ)) (S : Set (ℂ × ℝ × ℝ)), h '' straightBand i = s →
        (∃ L T, IsStripSurgery (Subtype.val '' (stereoInv '' (place.symm '' knot)))
            (Subtype.val '' (stereoInv '' (place.symm '' s))) L ∧
          IsSplitCap T ∧ T ∩ sphere 0 1 = L ∧ TopologicallyIsotopicRelBoundary (ballPoint '' S)
            (stripSurface (Subtype.val '' (stereoInv '' (place.symm '' knot)))
              (Subtype.val '' (stereoInv '' (place.symm '' s))) T)) →
        ∀ D, IsBandDisc i F D → ∃ A B : Set B4, Subtype.val '' A = D ∧
          Subtype.val '' B = ballPoint '' S ∧ Carries β A B := by
  obtain ⟨β, hβ⟩ := exists_strip_of_isBandDisc hF₀ F
  obtain ⟨γ, hγ⟩ := exists_sphereMap (h.trans place.symm)
  refine ⟨β.trans γ, ?_⟩
  rintro i _ S rfl ⟨L, T', hL', hT', rfl, hiso⟩ D hD
  obtain ⟨A, T, hA, hT, hL, hAT⟩ := hβ i D hD
  have hγ' : ∀ X : Set E3, stereoInv '' (place.symm '' (h '' X)) = γ '' (stereoInv '' X) :=
    fun X => by
      simp only [image_image, hγ]
      rfl
  rw [← hK, hγ', hγ'] at hL' hiso
  obtain ⟨T', rfl⟩ : ∃ B : Set B4, Subtype.val '' B = T' :=
    ⟨Subtype.val ⁻¹' T', by rw [Subtype.image_preimage_coe, inter_eq_right.2 hT'.1]⟩
  obtain ⟨B, hB⟩ : ∃ B : Set B4, Subtype.val '' B = ballPoint '' S :=
    ⟨Subtype.val ⁻¹' _, by rw [Subtype.image_preimage_coe, inter_eq_right.2 hiso.1]⟩
  rw [← hB, stripSurface_eq, topologicallyIsotopicRelBoundary_iff_carries] at hiso
  exact ⟨A, B, hA, hB, ((hAT.trans (carries_strip_of_isSplitCap γ hT hT' hL hL')).trans
    hiso.symm).congr fun _ => rfl⟩

/-- **The discs of the two bands** are topologically isotopic, if a homeomorphism of space carries
the knot of one frame with a square face and its two straight bands to the plumbing model. -/
theorem topologicallyIsotopicRelBoundary_of_model (hF₀ : HasSquareFace F₀) (h : E3 ≃ₜ ℂ × ℝ)
    (hK : h '' F₀.link.carrier = knot) (h0 : h '' straightBand 0 = firstShort)
    (h1 : h '' straightBand 1 = secondShort) (hD : IsBandDisc 0 F D) (hD' : IsBandDisc 1 F D') :
    TopologicallyIsotopicRelBoundary D D' := by
  obtain ⟨β, hβ⟩ := exists_carries_ballPoint hF₀ h hK F
  obtain ⟨A, B, rfl, hB, hAB⟩ := hβ 0 _ _ h0 exists_stripSurface_secondSurgery D hD
  obtain ⟨A', B', rfl, hB', hAB'⟩ := hβ 1 _ _ h1 exists_stripSurface_firstSurgery D' hD'
  obtain ⟨H, ⟨C, hC, hC', hH⟩, hHS⟩ := exists_homeomorph_surgeries
  have h2 := topologicallyIsotopicRelBoundary_ballPoint hC hC' hH (A := firstSurgery) (by
    rintro p ((hp | ⟨-, hp⟩) | ⟨-, h3, h4⟩)
    · exact hp.2.1
    · exact hp.symm ▸ zero_le_one
    · exact h4.symm ▸ add_nonneg zero_le_one h3)
  rw [hHS, ← hB, ← hB', topologicallyIsotopicRelBoundary_iff_carries] at h2
  exact topologicallyIsotopicRelBoundary_iff_carries.2 ((hAB.trans (h2.symm.trans hAB'.symm)).congr
    fun u => β.symm_apply_apply u)

end FurtherProofs.HaydenSundberg

end
