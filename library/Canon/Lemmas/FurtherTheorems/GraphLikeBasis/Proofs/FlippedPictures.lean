/-
Flat pictures with left and right exchanged.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughBands
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.TrackPictures
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BackwardPoints
import Canon.Lemmas.Skein.Relative.Reparam

/-!
# Flat pictures with left and right exchanged

The strands of a cable lie symmetrically over the interval of a banded point, so that the mirror
image of a flat picture is one between the same strands.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_flipped_picture`
-/

noncomputable section

open Function GilmerMasbaum Set
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- **Left and right exchanged**: a flat picture becomes one with the same strands at the edges,
read from right to left. -/
theorem exists_flipped_picture {m n N M : ℕ} {S : Set (ℝ × ℝ)} {b : Fin N → ℝ × ℝ → ℝ × ℝ}
    {a : Fin M → ℝ × ℝ → ℝ × ℝ} (h : IsFlatPicture m n S b a) :
    ∃ (b' : Fin N → ℝ × ℝ → ℝ × ℝ) (a' : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture m n ((fun z : ℝ × ℝ => (6 - z.1, z.2)) '' S) b' a' ∧
      Skein.bandSet b' ∪ Skein.arcSet a' =
        (fun z : ℝ × ℝ => (6 - z.1, z.2)) '' (Skein.bandSet b ∪ Skein.arcSet a) := by
  set f : ℝ × ℝ → ℝ × ℝ := fun z => (6 - z.1, z.2) with hf
  have hff : Involutive f := fun z => by simp [hf]
  have hfd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f :=
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
  have hplace : ∀ {k : ℕ} (r : Fin k) (t : ℝ), 6 - strandPlace k r t = strandPlace k r.rev (-t) :=
    fun r t => by
      rw [strandPlace, strandPlace, ← neg_cableStrand]
      ring
  have hbands : ∀ k V, f '' strandBands k V = strandBands k V := fun k V => by
    have h1 : ∀ z ∈ strandBands k V, f z ∈ strandBands k V := fun z ⟨hz, r, t, ht, e⟩ =>
      ⟨hz, r.rev, -t, ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, by rw [← hplace, ← e]⟩
    exact subset_antisymm (image_subset_iff.2 h1) fun z hz => ⟨_, h1 z hz, hff z⟩
  have hends : ∀ i, ∃ i', ∀ t, pictureEnd m n i' t = f (pictureEnd m n i (-t)) ∧
      f (pictureEnd m n i' (-t)) = pictureEnd m n i t := fun i => by
    induction i using Fin.addCases with
    | left r => exact ⟨Fin.castAdd n r.rev, fun t => by simp [pictureEnd, hf, hplace]⟩
    | right r => exact ⟨Fin.natAdd m r.rev, fun t => by simp [pictureEnd, hf, hplace]⟩
  have hset : Skein.bandSet (fun i p => f (b i p)) ∪
      Skein.arcSet (fun j q => f (a j (1 - q.1, q.2))) =
        f '' (Skein.bandSet b ∪ Skein.arcSet a) := by
    rw [image_union]
    refine congrArg₂ _ ?_ ?_ <;> ext z <;> constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, rfl⟩
    · rintro ⟨j, s, t, h0, h1, ht, rfl⟩
      exact ⟨_, ⟨j, 1 - s, t, sub_nonneg.2 h1, sub_le_self _ h0, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, s, t, h0, h1, ht, rfl⟩, rfl⟩
      exact ⟨j, 1 - s, t, sub_nonneg.2 h1, sub_le_self _ h0, ht, by simp⟩
  refine ⟨_, _, ⟨?_, ?_, fun z hz => ?_, ?_, ?_, fun j e => ?_⟩, hset⟩
  · refine (h.param.comp_neg.comp_left (ξ' := fun i t => f (pictureEnd m n i (-t))) hfd
      hff.injective.injOn (fun z _ => ?_) (fun z hz hz' => ?_) (fun z hz hz' => ?_)
      fun _ _ _ _ _ => rfl).congr_framedPoints (fun i => ?_) fun i => ?_
    · rw [mfderiv_eq_fderiv, ((hasFDerivAt_fst.const_sub 6).prodMk hasFDerivAt_snd).fderiv]
      exact fun v v' e => Prod.ext (neg_injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
    · rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff] at hz'
      refine ⟨show z ∈ pictureRegion from h.param.comp_neg.subset hz, ?_⟩
      rwa [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff]
    · rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff] at hz'
      refine ⟨show z ∈ pictureRegion from h.param.comp_neg.subset hz, ?_⟩
      rwa [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff]
    · obtain ⟨i', hi'⟩ := hends i
      exact ⟨i', fun t _ => (hi' t).1⟩
    · obtain ⟨i', hi'⟩ := hends i
      exact ⟨i', fun t _ => (hi' t).2⟩
  · rw [← h.core_eq, image_union]
    refine congrArg₂ _ ?_ ?_ <;> ext z <;> constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨_, ⟨i, s, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, rfl⟩
    · rintro ⟨j, s, hs, rfl⟩
      exact ⟨_, ⟨j, 1 - s, ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, s, hs, rfl⟩, rfl⟩
      exact ⟨j, 1 - s, ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩, by simp⟩
  · obtain ⟨w, hw, rfl⟩ := hset.subset hz
    rw [show (f w).1 - 3 = 3 - w.1 by simp only [hf]; ring, abs_sub_comm]
    exact h.over_interval w hw
  · rw [hset, ← image_inter_preimage, ← hbands, ← h.below]
    rfl
  · rw [hset, ← image_inter_preimage, ← hbands, ← h.above]
    rfl
  · obtain ⟨σ, δ, hσ, hδ, hs⟩ := h.ends j !e
    refine ⟨σ, δ, hσ, hδ, fun s hs' t ht => ?_⟩
    have key : ∀ s, Skein.endGerm (fun q => f (a j (1 - q.1, q.2))) e (s, t) =
        f (Skein.endGerm (a j) (!e) (s, -t)) := fun s => by
      cases e <;> simp [Skein.endGerm]
    rw [key, key, hs s hs' (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩]
    simp [hf]

end FurtherTheorems.GraphLikeBasis

end
