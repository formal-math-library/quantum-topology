import Canon.Lemmas.FurtherProofs.BlobGluing.GluedTerms
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.FreeLevels

/-!
# Levels that miss glued blobs

## Main results

* `FurtherProofs.BlobGluing.IsGlued.missesLevels_iff`: the blobs on a manifold that is cut at a
  level miss an interval of levels if those on one of the parts do.
-/

open PLBlob

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X Y W : Manifold (n + 1)}

/-- The points of a blob of a part. -/
theorem forall_map_push {i : X → W} (hi : IsPart i) (b : Blob X) {P : W → Prop} :
    (∀ y, P ((b.push hi).map y)) ↔ ∀ y, P (i (b.map y)) := by
  rw [Blob.map_push]
  exact ((b.pushHomeo hi).symm.surjective.forall (p := fun y => P (i (b.map y)))).symm

/-- The blobs on a manifold that is cut at the height `t` miss an interval of heights if those below
or those above `t` do. -/
theorem IsGlued.missesLevels_iff {i : X → W} {j : Y → W} {hi : IsPart i} {hj : IsPart j} {t : ℝ}
    (h : 0 < t) (h' : t < 1) {f : W → ℝ} {f₁ : X → ℝ} {f₂ : Y → ℝ} (h₁ : ∀ x, f (i x) = t * f₁ x)
    (h₂ : ∀ y, f (j y) = t + (1 - t) * f₂ y) (h₁' : ∀ x, f₁ x ≤ 1) (h₂' : ∀ y, 0 ≤ f₂ y)
    {a : Finset (Blob X) × S.Field X} {b : Finset (Blob Y) × S.Field Y}
    {d : Finset (Blob W) × S.Field W} (hd : IsGlued hi hj a b d) :
    MissesLevels (orderedBlob W) f d.1 ↔
      MissesLevels (orderedBlob X) f₁ a.1 ∨ MissesLevels (orderedBlob Y) f₂ b.1 := by
  have ht : 0 < 1 - t := sub_pos.2 h'
  have key (P : Blob W → Prop) : (∀ s ∈ d.1, P s) ↔
      (∀ s ∈ a.1, P (s.push hi)) ∧ ∀ s ∈ b.1, P (s.push hj) := by
    refine ⟨fun H => ⟨fun s hs => H _ ((hd.mem_iff _).2 (.inl ⟨s, hs, rfl⟩)),
      fun s hs => H _ ((hd.mem_iff _).2 (.inr ⟨s, hs, rfl⟩))⟩, fun H s hs => ?_⟩
    rcases (hd.mem_iff s).1 hs with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    exacts [H.1 c hc, H.2 c hc]
  have key' (u v : ℝ) : (∀ s ∈ d.1, (∀ y, f (s.map y) ≤ u) ∨ ∀ y, v ≤ f (s.map y)) ↔
      (∀ s ∈ a.1, (∀ y, t * f₁ (s.map y) ≤ u) ∨ ∀ y, v ≤ t * f₁ (s.map y)) ∧
        ∀ s ∈ b.1, (∀ y, t + (1 - t) * f₂ (s.map y) ≤ u) ∨ ∀ y, v ≤ t + (1 - t) * f₂ (s.map y) := by
    rw [key]
    simp only [forall_map_push hi _ (P := fun x => f x ≤ u),
      forall_map_push hi _ (P := fun x => v ≤ f x), forall_map_push hj _ (P := fun x => f x ≤ u),
      forall_map_push hj _ (P := fun x => v ≤ f x), h₁, h₂]
  constructor
  · rintro ⟨u, v, hu, huv, hv, H⟩
    have H := (key' u v).1 H
    rcases lt_or_ge u t with hut | hut
    · refine .inl ⟨u / t, min v t / t, by positivity, by gcongr; exact lt_min huv hut,
        (div_le_one h).2 (min_le_right _ _), fun s hs => (H.1 s hs).imp (fun H y => ?_)
          fun H y => ?_⟩
      · exact (le_div_iff₀' h).2 (H y)
      · exact (div_le_iff₀' h).2 ((min_le_left _ _).trans (H y))
    · refine .inr ⟨(u - t) / (1 - t), (v - t) / (1 - t), div_nonneg (sub_nonneg.2 hut) ht.le,
        by gcongr, (div_le_one ht).2 (by gcongr), fun s hs => (H.2 s hs).imp (fun H y => ?_)
          fun H y => ?_⟩
      · exact (le_div_iff₀' ht).2 (le_sub_iff_add_le'.2 (H y))
      · exact (div_le_iff₀' ht).2 (sub_le_iff_le_add'.2 (H y))
  · rintro (⟨u, v, hu, huv, hv, H⟩ | ⟨u, v, hu, huv, hv, H⟩)
    · refine ⟨t * u, t * v, by positivity, by gcongr, by nlinarith, (key' _ _).2 ⟨fun s hs =>
        (H s hs).imp (fun H y => ?_) fun H y => ?_, fun s hs => .inr fun y => ?_⟩⟩
      · exact mul_le_mul_of_nonneg_left (H y) h.le
      · exact mul_le_mul_of_nonneg_left (H y) h.le
      · exact (mul_le_of_le_one_right h.le hv).trans (le_add_of_nonneg_right
          (mul_nonneg ht.le (h₂' _)))
    · refine ⟨t + (1 - t) * u, t + (1 - t) * v, by positivity, by gcongr, by nlinarith,
        (key' _ _).2 ⟨fun s hs => .inl fun y => ?_, fun s hs => (H s hs).imp (fun H y => ?_)
          fun H y => ?_⟩⟩
      · exact (mul_le_of_le_one_right h.le (h₁' _)).trans (le_add_of_nonneg_right
          (mul_nonneg ht.le hu))
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (H y) ht.le) t
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (H y) ht.le) t

end FurtherProofs.BlobGluing

end
