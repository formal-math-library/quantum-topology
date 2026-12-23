/-
Homeomorphisms that carry the middles of strips to given arcs.
-/
import Canon.Lemmas.FloerAnalysis.Contact.PageRegion
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Lemmas.StatementNotions.StateSurface.LineMaps

/-!
# Arcs across strips

The middle of a strip and another arc across it with the same ends differ by a homeomorphism that
rests off the open strip.  Disjoint strips may be moved at once.

## Main results

* `FurtherProofs.ContactClass.exists_homeomorph_image_midLine`: the homeomorphism.
-/

open Set Function FloerAnalysis.Contact

noncomputable section

namespace FurtherProofs.ContactClass

/-- The interior of the closed strip. -/
theorem interior_closedStrip : interior closedStrip = openStrip := by
  have h := Complex.interior_reProdIm (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1)
  rwa [interior_Icc, interior_Icc] at h

/-- The middle of the closed strip is a segment. -/
theorem midLine_eq_segment : midLine = segment ℝ (0 : ℂ) 1 := by
  ext z
  rw [segment_eq_image]
  constructor
  · rintro ⟨hz, him⟩
    exact ⟨z.re, hz.1, Complex.ext (by simp) (by simp [him])⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [ht.1, ht.2]

/-- **Arcs across strips.**  The middles of disjoint strips are carried to given arcs with the
same ends by a homeomorphism that rests off the open strips. -/
theorem exists_homeomorph_image_midLine {S : Type*} [TopologicalSpace S] [T2Space S] {ι : Type*}
    [Finite ι] {G : ι → ℂ → S} (hc : ∀ i, ContinuousOn (G i) closedStrip)
    (hi : ∀ i, InjOn (G i) closedStrip)
    (hdisj : Pairwise fun i j => Disjoint (G i '' closedStrip) (G j '' closedStrip))
    (hopen : ∀ i, IsOpen (G i '' openStrip)) {γ : ι → Set ℂ} (hγ : ∀ i, Jordan.IsArc (γ i) 0 1)
    (hγs : ∀ i, γ i ⊆ openStrip ∪ {0, 1}) :
    ∃ Φ : S ≃ₜ S, (∀ x, (∀ i, x ∉ G i '' openStrip) → Φ x = x) ∧
      ∀ i, Φ '' (G i '' midLine) = G i '' γ i := by
  have hsub := openStrip_subset_closedStrip
  have hconv : Convex ℝ closedStrip :=
    ((convex_Icc 0 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (-1) 1).linear_preimage Complex.imLm)
  have hfr : ∀ z ∈ closedStrip, z ∉ openStrip → z ∈ frontier closedStrip := fun z hz hz' =>
    ⟨subset_closure hz, by rwa [interior_closedStrip]⟩
  have hmid : midLine ⊆ openStrip ∪ {0, 1} := by
    rintro z ⟨⟨⟨h0, h1⟩, -⟩, him⟩
    rcases h0.eq_or_lt with h0 | h0
    · exact Or.inr (Or.inl (Complex.ext h0.symm him))
    rcases h1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inr (Complex.ext h1 him))
    · exact Or.inl ⟨⟨h0, h1⟩, by simp [him]⟩
  -- in the plane
  have hplane : ∀ i, ∃ Φ : ℂ ≃ₜ ℂ, (∀ z ∉ openStrip, Φ z = z) ∧ Φ '' midLine = γ i := fun i => by
    have h := Jordan.exists_homeomorph_crosscut_of_convex hconv isCompact_closedStrip
      (midLine_eq_segment ▸ Jordan.isArc_segment zero_ne_one) (hγ i)
      (hfr 0 (by simp [closedStrip]) (by simp [openStrip]))
      (hfr 1 (by simp [closedStrip]) (by simp [openStrip]))
    rw [interior_closedStrip] at h
    exact h hmid (hγs i)
  choose Φ hΦ hΦm using hplane
  have hmaps : ∀ i z, z ∈ closedStrip ↔ Φ i z ∈ closedStrip := fun i z => by
    by_cases hz : z ∈ openStrip
    · refine iff_of_true (hsub hz) (hsub ?_)
      by_contra h
      exact h (by rwa [(Φ i).injective (hΦ i _ h)])
    · rw [hΦ i z hz]
  -- in each strip
  have hstrip : ∀ i, ∃ T : S ≃ₜ S, (∀ z ∈ closedStrip, T (G i z) = G i (Φ i z)) ∧
      ∀ x ∉ G i '' openStrip, T x = x := fun i => by
    have := isCompact_iff_compactSpace.1 isCompact_closedStrip
    have himg : closedStrip.domRestrict (G i) '' (Subtype.val ⁻¹' openStrip) =
        G i '' openStrip := by
      rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    obtain ⟨T, hT, hTr⟩ := Manifold3.GluePieces.exists_homeomorph_extend_fixing
      ((hc i).domRestrict.isClosedEmbedding (injOn_iff_injective.1 (hi i)))
      (V := Subtype.val ⁻¹' openStrip) (himg ▸ hopen i) ((Φ i).subtype (hmaps i))
      fun z hz => Subtype.ext (hΦ i z hz)
    refine ⟨T, fun z hz => hT ⟨z, hz⟩, fun x hx => ?_⟩
    by_cases h : x ∈ range (closedStrip.domRestrict (G i))
    · obtain ⟨z, rfl⟩ := h
      have hz : z.1 ∉ openStrip := fun h => hx ⟨z, h, rfl⟩
      exact (hT z).trans (congrArg (G i) (hΦ i z hz))
    · exact hTr x h
  choose T hT hTfix using hstrip
  obtain ⟨g, hg, hgfix⟩ := StatementNotions.StateSurfaceGuts.exists_homeomorph_of_disjoint
    (U := fun i => G i '' openStrip)
    (fun i j hij => (hdisj hij).mono (image_mono hsub) (image_mono hsub)) T hTfix
  refine ⟨g, hgfix, fun i => ?_⟩
  rw [← hΦm i, image_image, image_image]
  refine image_congr fun z hz => ?_
  by_cases h : z ∈ openStrip
  · rw [hg i _ ⟨z, h, rfl⟩, hT i z hz.1]
  · rw [hΦ i z h]
    refine hgfix _ fun j hj => ?_
    obtain ⟨w, hw, hwz⟩ := hj
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) ⟨w, hsub hw, hwz⟩ ⟨z, hz.1, rfl⟩
    exact h (hi j (hsub hw) hz.1 hwz ▸ hw)

end FurtherProofs.ContactClass
