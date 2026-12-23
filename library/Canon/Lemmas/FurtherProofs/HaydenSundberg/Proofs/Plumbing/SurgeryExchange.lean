/-
The two compressed sheets of the plumbing model are the same up to a homeomorphism.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.EdgeCopies
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Plumbing.Separation

/-!
# The exchange of the two compressed sheets

When the two discs of the plumbing model are moved apart, off the sheet, they are two compressing
discs whose boundaries cross once.  So the two compressed sheets differ by a homeomorphism of
space-time that rests outside a compact set of positive times.

## Main results

* `FurtherProofs.HaydenSundberg.Plumbing.exists_homeomorph_surgeries`
-/

open Set Metric Filter Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The common point of the boundaries of the two discs, in the coordinates of the tubes. -/
private abbrev crossing : (ℝ × ℝ) × ℝ × ℝ := ((0, -1), 0, 0)

/-- The tubes lie at positive times. -/
private theorem time_pos {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) {p : (ℝ × ℝ) × ℝ × ℝ}
    (hp : p ∈ tubeModel η) : 0 < (firstTube p).2.2 ∧ 0 < (secondTube p).2.2 := by
  obtain ⟨h1, h2⟩ := mem_tubeModel.1 hp
  have hx : |p.1.1| ≤ 1 + η := (norm_fst_le p.1).trans h1
  have ha := abs_le.1 ((norm_snd_le p.1).trans h1)
  have hq := abs_le.1 ((norm_snd_le p.2).trans h2)
  constructor
  · obtain ⟨k, hk⟩ : ∃ k, k = 1 + (p.1.2 + max 0 p.1.2) + p.2.2 := ⟨_, rfl⟩
    have h3 : (firstTube p).2.2 = 1 + firstDepth ((turn k : ℂ) * (⟨2 * p.1.1, 4 * p.2.1⟩ : ℂ), k) -
        p.2.2 := by
      rw [hk]
      rfl
    have h4 : -(15 / 16) < k * (3 - k) := by
      rcases le_total p.1.2 0 with h | h
      · rw [max_eq_left h] at hk
        nlinarith
      · rw [max_eq_right h] at hk
        nlinarith
    have h5 : -(15 / 16) < 2 - |2 * p.1.1| := by
      rw [abs_mul, abs_of_pos two_pos]
      linarith
    have h6 := lt_min (lt_min h4 (by norm_num : -(15 / 16) < (3 / 4 : ℝ))) h5
    rw [h3, firstDepth_turn_mul]
    linarith
  · have h3 : (secondTube p).2.2 = 1 + min ((p.1.2 + 1 + p.2.2) * (2 - (p.1.2 + 1 + p.2.2)))
        (4 - |4 * p.1.1|) + p.2.2 := rfl
    have h4 : -(15 / 16) < (p.1.2 + 1 + p.2.2) * (2 - (p.1.2 + 1 + p.2.2)) := by nlinarith
    have h5 : -(15 / 16) < 4 - |4 * p.1.1| := by
      rw [abs_mul, abs_of_pos four_pos]
      linarith
    have h6 := lt_min h4 h5
    rw [h3]
    linarith

/-- The sheet compressed along the image of a tube under a homeomorphism that keeps the sheet. -/
private theorem compress_trans {φ : ℂ × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ} (hφ : φ '' sheet = sheet)
    (c : (ℝ × ℝ) × ℝ × ℝ → ℂ × ℝ × ℝ) (ε : ℝ) :
    compress sheet (φ ∘ c) ε = φ '' compress sheet c ε := by
  rw [compress, compress, rimStrip, rimStrip, parallelDiscs, parallelDiscs, image_union,
    image_sdiff φ.injective, hφ, image_comp, image_comp]

/-- **The two compressed sheets** are the same up to a homeomorphism. -/
theorem exists_homeomorph_surgeries : ∃ H, IsLate H ∧ H '' firstSurgery = secondSurgery := by
  obtain ⟨φ, C, hC, hCS, hφ, hφd⟩ := exists_homeomorph_separation
  have hφL : IsLate φ := ⟨C, hC, fun p hp => (hCS hp).1, hφ⟩
  have hfix : ∀ p ∈ sheet, φ p = p := fun p hp => hφ p fun h => (hCS h).2 hp
  have hφS : ∀ p, φ p ∈ sheet ↔ p ∈ sheet := fun p =>
    ⟨fun h => by rwa [φ.injective (hfix _ h)] at h, fun h => (hfix p h).symm ▸ h⟩
  have hφS' : φ '' sheet = sheet := by
    ext q
    obtain ⟨p, rfl⟩ := φ.surjective q
    rw [φ.injective.mem_set_image, hφS]
  -- the common point of the boundaries
  have h0 : ‖((0, -1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hy : firstTube crossing ∈ sheet :=
    (isDiscTube_firstTube.mem_iff crossing (by rw [h0]; norm_num) (by simp)).2 ⟨h0, rfl⟩
  have hy' : firstTube crossing = secondTube crossing := by
    rw [firstTube_eq (by simp) (by simp) (by simp)]
    congr 1
    simp [exchangeCoord]
  have hmeet : ∀ z z' : ℝ × ℝ, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → firstTube (z, 0) = φ (secondTube (z', 0)) →
      firstTube (z, 0) = (0, 0, 1) := fun z z' hz hz' h =>
    hφd.le ⟨firstTube_mem_firstDisc hz, secondTube (z', 0), secondTube_mem_secondDisc hz', h.symm⟩
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ p, dist p crossing ≤ δ → firstTube p ∉ C := by
    have h1 : firstTube ⁻¹' Cᶜ ∈ 𝓝 crossing :=
      (hC.isClosed.isOpen_compl.preimage firstTube.continuous).mem_nhds fun h => (hCS h).2 hy
    exact nhds_basis_closedBall.mem_iff.1 h1
  obtain ⟨η, hη, hη', hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 16 ∧ η ≤ δ :=
    ⟨min (1 / 16) δ, lt_min (by norm_num) hδ, min_le_left _ _, min_le_right _ _⟩
  have hpair : IsExchangePair sheet firstTube.toOpenPartialHomeomorph
      (secondTube.trans φ).toOpenPartialHomeomorph η := by
    refine ⟨hη, ⟨fun _ _ _ => mem_univ _, fun p h1 h2 => ?_⟩, ⟨fun _ _ _ => mem_univ _,
      fun p h1 h2 => ?_⟩, fun p h1 h2 h3 => ?_, fun z z' hz hz' h => ?_⟩
    · exact isDiscTube_firstTube.mem_iff p (by linarith) (by linarith)
    · exact (hφS _).trans (isDiscTube_secondTube.mem_iff p (by linarith) (by linarith))
    · show firstTube p = φ (secondTube (exchangeCoord p))
      rw [← firstTube_eq (by linarith) (by linarith) (by linarith), hφ _ (hδC p ?_)]
      refine le_trans (max_le (max_le ?_ ?_) ?_) hηδ
      · rwa [Real.dist_eq, sub_zero]
      · rwa [Real.dist_eq, sub_neg_eq_add]
      · exact (dist_zero_right p.2).trans_le h3
    · have h1 := hmeet z z' hz hz' h
      have h2 := hmeet (0, -1) (0, -1) h0.le h0.le (by
        show firstTube crossing = φ (secondTube crossing)
        rw [← hy', hfix _ hy])
      exact congrArg Prod.fst (firstTube.injective (h1.trans h2.symm))
  obtain ⟨H, hH, hHs⟩ := hpair.exists_homeomorph_compress (half_pos hη) (half_lt_self hη)
    (half_pos hη) (half_lt_self hη)
  have hHL : IsLate H := by
    refine ⟨firstTube '' tubeModel η ∪ φ '' (secondTube '' tubeModel η),
      ((isCompact_tubeModel η).image firstTube.continuous).union
        (((isCompact_tubeModel η).image secondTube.continuous).image φ.continuous), ?_,
      fun p hp => hHs p (fun h => hp (.inl h)) fun h => hp (.inr ?_)⟩
    · rintro _ (⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
      · exact (time_pos hη hη' hp).1
      · by_cases h : φ (secondTube p) ∈ C
        · exact (hCS h).1
        · rw [φ.injective (hφ _ h)]
          exact (time_pos hη hη' hp).2
    · rwa [image_image]
  obtain ⟨H₁, hL₁, h₁⟩ := exists_homeomorph_firstSurgery (half_pos hη) (by linarith)
  obtain ⟨H₂, hL₂, h₂⟩ := exists_homeomorph_secondSurgery (half_pos hη) (by linarith)
  refine ⟨H₁.symm.trans (H.trans (φ.symm.trans H₂)),
    hL₁.symm.trans (hHL.trans (hφL.symm.trans hL₂)), ?_⟩
  have h3 : H '' compress sheet firstTube (η / 2) = φ '' compress sheet secondTube (η / 2) :=
    hH.trans (compress_trans hφS' secondTube (η / 2))
  change (H₂ ∘ φ.symm ∘ H ∘ H₁.symm) '' firstSurgery = secondSurgery
  rw [image_comp, image_comp, image_comp, ← h₁, ← image_comp H₁.symm, H₁.symm_comp_self, image_id,
    h3, ← image_comp φ.symm, φ.symm_comp_self, image_id, h₂]

end FurtherProofs.HaydenSundberg.Plumbing

end
