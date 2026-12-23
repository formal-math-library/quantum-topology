/-
Vertical juxtaposition of Kirby tangles is associative and has units, up to isotopy.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Heights

/-!
# The laws of vertical juxtaposition

Changes of the heights show that vertical juxtaposition of Kirby tangles is associative and has
vertical strands as units, up to isotopy, and that the two parts may have any heights.

## Main results

* `Kirby.CubeTangle.IsStack.assoc`: associativity.
* `Kirby.CubeTangle.IsStack.isIsotopic_of_strands_above`,
  `Kirby.CubeTangle.IsStack.isIsotopic_of_strands_below`: vertical strands are units.
* `Kirby.CubeTangle.IsStack.isIsotopic_of_cut`: other heights of the two parts.
-/

open Function Set TangleB

noncomputable section

namespace Kirby.CubeTangle

variable {X Y Z W : Finset ℝ} {K K' : CubeTangle X Z} {K₁ : CubeTangle X Y} {K₂ : CubeTangle Y Z}

theorem mem_undotted_zero_iff (K : CubeTangle X Y) {x y : ℝ} :
    (x, y, 0) ∈ K.undotted ↔ x ∈ X ∧ y = 0 := by
  have h : (x, y, 0) ∈ K.undotted → y = 0 := fun h => by
    rcases K.toKirbyTangle.mem_openBox_or_mem_endLines h with h | h
    exacts [absurd h.2.2.2.2.1 (lt_irrefl _), h.2.2.1]
  have e := K.toKirbyTangle.mem_source_iff x
  rw [K.source_eq] at e
  rw [e]
  constructor
  · intro hp
    obtain rfl := h hp
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact hp

theorem mem_undotted_one_iff (K : CubeTangle X Y) {x y : ℝ} :
    (x, y, 1) ∈ K.undotted ↔ x ∈ Y ∧ y = 0 := by
  have h : (x, y, 1) ∈ K.undotted → y = 0 := fun h => by
    rcases K.toKirbyTangle.mem_openBox_or_mem_endLines h with h | h
    exacts [absurd h.2.2.2.2.2 (by rw [K.height_eq]; exact lt_irrefl _), h.2.2.1]
  have e := K.toKirbyTangle.mem_target_iff x
  rw [K.target_eq, K.height_eq] at e
  rw [e]
  constructor
  · intro hp
    obtain rfl := h hp
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact hp

/-- The points of a stack. -/
theorem IsStack.mem_undotted_iff (h : K₁.IsStack K₂ K) {x y z : ℝ} :
    (x, y, z) ∈ K.undotted ↔ (x, y, 2 * z) ∈ K₁.undotted ∨ (x, y, 2 * z - 1) ∈ K₂.undotted := by
  rw [h.1]
  refine or_congr ⟨?_, fun h => ⟨_, h, by simp⟩⟩ ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  · rintro ⟨⟨x', y', z'⟩, hp, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rwa [mul_div_cancel₀ _ two_ne_zero]
  · rintro ⟨⟨x', y', z'⟩, hp, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rwa [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

/-- The middle level of a stack is a seam. -/
theorem IsStack.isSeam_half (h : K₁.IsStack K₂ K) : K.IsSeam (1 / 2) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := K₁.isSeam_one.1
  obtain ⟨δ₂, hδ₂, h₂⟩ := K₂.isSeam_zero.1
  have key : ∀ z ∈ Icc (0 : ℝ) 1, |z - 1 / 2| < min δ₁ δ₂ / 2 →
      ∀ x y, (x, y, z) ∈ K.undotted ↔ x ∈ Y ∧ y = 0 := fun z hz hzb x y => by
    obtain ⟨h3, h4⟩ := abs_sub_lt_iff.1 hzb
    have h5 := min_le_left δ₁ δ₂
    have h6 := min_le_right δ₁ δ₂
    have e₁ : 2 * z ≤ 1 → ((x, y, 2 * z) ∈ K₁.undotted ↔ x ∈ Y ∧ y = 0) := fun h => by
      rw [h₁ _ ⟨by linarith [hz.1], h⟩ (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩),
        K₁.mem_undotted_one_iff]
    have e₂ : 1 ≤ 2 * z → ((x, y, 2 * z - 1) ∈ K₂.undotted ↔ x ∈ Y ∧ y = 0) := fun h => by
      rw [h₂ _ ⟨by linarith, by linarith [hz.2]⟩ (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩),
        K₂.mem_undotted_zero_iff]
    rw [h.mem_undotted_iff]
    rcases le_total (2 * z) 1 with h7 | h7
    · rw [e₁ h7, or_iff_left_iff_imp]
      exact fun h8 => (e₂ (sub_nonneg.1 (mem_Icc_of_mem_undotted h8).1)).1 h8
    · rw [e₂ h7, or_iff_right_iff_imp]
      exact fun h8 => (e₁ (mem_Icc_of_mem_undotted h8).2).1 h8
  refine ⟨⟨min δ₁ δ₂ / 2, by positivity, fun z hz hzb x y => ?_⟩, fun Δ hΔ p hp => ?_⟩
  · rw [key z hz hzb, key (1 / 2) ⟨by norm_num, by norm_num⟩ (by simpa using ⟨hδ₁, hδ₂⟩)]
  · rw [h.2] at hΔ
    rcases hΔ with ⟨Δ, hΔ, rfl⟩ | ⟨Δ, hΔ, rfl⟩ <;> obtain ⟨q, hq, rfl⟩ := hp <;>
      obtain ⟨-, -, -, -, h3, h4⟩ := subset_openBox_of_mem_disks hΔ hq <;> simp only <;>
      intro h5 <;> linarith

/-- The seams of the lower part of a stack. -/
theorem IsStack.isSeam_lower (h : K₁.IsStack K₂ K) {b : ℝ} (hb : b < 1) (h₁ : K₁.IsSeam b) :
    K.IsSeam (b / 2) := by
  obtain ⟨⟨δ, hδ, h₁⟩, h₂⟩ := h₁
  have key : ∀ z < (1 / 2 : ℝ), ∀ x y, (x, y, z) ∈ K.undotted ↔ (x, y, 2 * z) ∈ K₁.undotted :=
    fun z hz x y => by
      rw [h.mem_undotted_iff, or_iff_left_iff_imp]
      exact fun h8 => absurd (mem_Icc_of_mem_undotted h8).1 (by simp only; linarith)
  refine ⟨⟨min (δ / 2) ((1 - b) / 2), lt_min (by positivity) (by linarith),
    fun z hz hzb x y => ?_⟩, fun Δ hΔ p hp => ?_⟩
  · obtain ⟨h3, h4⟩ := lt_min_iff.1 hzb
    have h5 := (abs_sub_lt_iff.1 h4).1
    rw [key z (by linarith), key (b / 2) (by linarith), mul_div_cancel₀ _ two_ne_zero]
    refine h₁ (2 * z) ⟨by linarith [hz.1], by linarith⟩ ?_ x y
    rw [show 2 * z - b = 2 * (z - b / 2) by ring, abs_mul, abs_two]
    linarith
  · rw [h.2] at hΔ
    rcases hΔ with ⟨Δ, hΔ, rfl⟩ | ⟨Δ, hΔ, rfl⟩ <;> obtain ⟨q, hq, rfl⟩ := hp <;> simp only <;>
      intro h5
    · exact h₂ Δ hΔ q hq (by linarith)
    · linarith [(subset_openBox_of_mem_disks hΔ hq).2.2.2.2.1]

variable {K₃ : CubeTangle Z W} {K₁₂ : CubeTangle X Z} {K₂₃ : CubeTangle Y W} {L L' : CubeTangle X W}

/-- **Vertical juxtaposition is associative**, up to isotopy. -/
theorem IsStack.assoc (h₁₂ : K₁.IsStack K₂ K₁₂) (h : K₁₂.IsStack K₃ L) (h₂₃ : K₂.IsStack K₃ K₂₃)
    (h' : K₁.IsStack K₂₃ L') : L.IsIsotopic L' := by
  obtain ⟨φ, hφ, h₁, h₂, h₃⟩ := IsPiecewiseDiffeo.exists_regroup
  -- the three parts
  have hI : ∀ {X Y : Finset ℝ} {K : CubeTangle X Y} {p : ℝ × ℝ × ℝ},
      (p ∈ K.undotted ∨ ∃ Δ ∈ K.disks, p ∈ Δ) → p.2.2 ∈ Icc (0 : ℝ) 1 := fun {X Y K p} hp => by
    rcases hp with hp | ⟨Δ, hΔ, hp⟩
    exacts [mem_Icc_of_mem_undotted hp,
      Ioo_subset_Icc_self (subset_openBox_of_mem_disks hΔ hp).2.2.2.2]
  have e₁ : ∀ z ∈ Icc (0 : ℝ) 1, φ (z / 2 / 2) = z / 2 := fun z hz => by
    rw [h₁ _ (by linarith [hz.2])]
    ring
  have e₂ : ∀ z ∈ Icc (0 : ℝ) 1, φ ((z + 1) / 2 / 2) = (z / 2 + 1) / 2 := fun z hz => by
    rw [h₂ _ (by linarith [hz.1]) (by linarith [hz.2])]
    ring
  have e₃ : ∀ z ∈ Icc (0 : ℝ) 1, φ ((z + 1) / 2) = ((z + 1) / 2 + 1) / 2 := fun z hz => by
    rw [h₃ _ (by linarith [hz.1])]
    ring
  refine isIsotopic_of_heights hφ ?_ ?_ (fun b hb => ?_) ?_ ?_
  · rw [h₁ 0 (by norm_num), mul_zero]
  · rw [h₃ 1 (by norm_num)]
    norm_num
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨⟨by norm_num, by norm_num⟩, h.isSeam_half⟩
    · have h4 := h.isSeam_lower (by norm_num) h₁₂.isSeam_half
      rw [Finset.mem_singleton.1 hb]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num at h4 ⊢; exact h4⟩
  · rw [h.1, h₁₂.1, h'.1, h₂₃.1]
    simp only [image_union, image_image, union_assoc]
    refine congrArg₂ (· ∪ ·) ?_ (congrArg₂ (· ∪ ·) ?_ ?_) <;>
      refine image_congr fun p hp => ?_
    · rw [e₁ _ (hI (Or.inl hp))]
    · rw [e₂ _ (hI (Or.inl hp))]
    · rw [e₃ _ (hI (Or.inl hp))]
  · rw [h.2, h₁₂.2, h'.2, h₂₃.2]
    simp only [image_union, image_image, union_assoc]
    refine congrArg₂ (· ∪ ·) ?_ (congrArg₂ (· ∪ ·) ?_ ?_) <;>
      refine image_congr fun Δ hΔ => image_congr fun p hp => ?_
    · rw [e₁ _ (hI (Or.inr ⟨Δ, hΔ, hp⟩))]
    · rw [e₂ _ (hI (Or.inr ⟨Δ, hΔ, hp⟩))]
    · rw [e₃ _ (hI (Or.inr ⟨Δ, hΔ, hp⟩))]

/-- **Vertical strands on top** of a Kirby tangle do not change its isotopy class. -/
theorem IsStack.isIsotopic_of_strands_above {K K' : CubeTangle X Y} {S : CubeTangle Y Y}
    (hS : S.undotted = {p | p.1 ∈ Y ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1}) (hS' : S.disks = ∅)
    (h : K.IsStack S K') : K.IsIsotopic K' := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := K.isSeam_one.exists_forall
  obtain ⟨b, hb₀, hb⟩ := exists_between (max_lt one_half_lt_one (sub_lt_self 1 hδ))
  obtain ⟨hb₁, hb₂⟩ := max_lt_iff.1 hb₀
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hb⟩
  have hz : ∀ z ∈ Icc b 1, K.IsSeam z ∧ ∀ x y, (x, y, z) ∈ K.undotted ↔ x ∈ Y ∧ y = 0 := by
    intro z hz
    obtain ⟨h₃, h₄⟩ := h₁ z ⟨by linarith [hz.1], hz.2⟩ (abs_sub_lt_iff.2
      ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    exact ⟨h₃, fun x y => by rw [h₄, K.mem_undotted_one_iff]⟩
  obtain ⟨φ, hφ, h0, h1, hl, -⟩ := IsPiecewiseDiffeo.exists_bend hbI (t := b / 2)
    ⟨by linarith, by linarith⟩
  have hl' : ∀ z ≤ b, φ z = z / 2 := fun z hz => by
    rw [hl z hz]
    field_simp
  refine isIsotopic_of_heights hφ h0 h1 (fun b' hb' => ?_) (undotted_eq_image_of_forall
    hφ.strictMono hφ.surjective h0 h1 fun z hzI x y => ?_) ?_
  · rw [Finset.mem_singleton.1 hb']
    exact ⟨hbI, (hz b ⟨le_rfl, hb.le⟩).1⟩
  · rw [h.mem_undotted_iff]
    rcases le_total z b with hzb | hzb
    · rw [hl' z hzb, mul_div_cancel₀ _ two_ne_zero, or_iff_left_iff_imp]
      exact fun h3 => absurd (mem_Icc_of_mem_undotted h3).1 (by simp only; linarith)
    · rw [(hz z ⟨hzb, hzI.2⟩).2]
      have h3 : b / 2 ≤ φ z := hl' b le_rfl ▸ hφ.strictMono.monotone hzb
      have h4 : φ z ≤ 1 := h1 ▸ hφ.strictMono.monotone hzI.2
      have hSz : ∀ w, (x, y, w) ∈ S.undotted ↔ x ∈ Y ∧ y = 0 ∧ w ∈ Icc 0 1 := fun w => by
        rw [hS]
        rfl
      rw [hSz]
      rcases le_total (2 * φ z) 1 with h5 | h5
      · rw [(hz _ ⟨by linarith, h5⟩).2]
        tauto
      · rw [or_iff_right_iff_imp.2]
        · exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by linarith, by linarith⟩⟩
        · intro h6
          have h7 : 2 * φ z = 1 := le_antisymm (mem_Icc_of_mem_undotted h6).2 h5
          rw [h7, K.mem_undotted_one_iff] at h6
          exact ⟨h6.1, h6.2, by simp [h7]⟩
  · rw [h.2, hS', image_empty, union_empty]
    refine image_congr fun Δ hΔ => image_congr fun p hp => ?_
    have h3 := h₂ Δ hΔ p hp
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 (subset_openBox_of_mem_disks hΔ hp).2.2.2.2.2)] at h3
    rw [hl' _ (by linarith)]

/-- **Vertical strands below** a Kirby tangle do not change its isotopy class. -/
theorem IsStack.isIsotopic_of_strands_below {K K' : CubeTangle X Y} {S : CubeTangle X X}
    (hS : S.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1}) (hS' : S.disks = ∅)
    (h : S.IsStack K K') : K.IsIsotopic K' := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := K.isSeam_zero.exists_forall
  obtain ⟨b, hb, hb₀⟩ := exists_between (lt_min one_half_pos hδ)
  obtain ⟨hb₁, hb₂⟩ := lt_min_iff.1 hb₀
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hz : ∀ z ∈ Icc 0 b, K.IsSeam z ∧ ∀ x y, (x, y, z) ∈ K.undotted ↔ x ∈ X ∧ y = 0 := by
    intro z hz
    obtain ⟨h₃, h₄⟩ := h₁ z ⟨hz.1, by linarith [hz.2]⟩ (abs_sub_lt_iff.2
      ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    exact ⟨h₃, fun x y => by rw [h₄, K.mem_undotted_zero_iff]⟩
  obtain ⟨φ, hφ, h0, h1, -, hr⟩ := IsPiecewiseDiffeo.exists_bend hbI (t := (b + 1) / 2)
    ⟨by linarith, by linarith⟩
  have hr' : ∀ z, b ≤ z → φ z = (z + 1) / 2 := fun z hz => by
    have h3 : 1 - b ≠ 0 := by linarith
    rw [hr z hz]
    field_simp
    ring
  refine isIsotopic_of_heights hφ h0 h1 (fun b' hb' => ?_) (undotted_eq_image_of_forall
    hφ.strictMono hφ.surjective h0 h1 fun z hzI x y => ?_) ?_
  · rw [Finset.mem_singleton.1 hb']
    exact ⟨hbI, (hz b ⟨hb.le, le_rfl⟩).1⟩
  · rw [h.mem_undotted_iff]
    rcases le_total b z with hzb | hzb
    · rw [hr' z hzb, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, or_iff_right_iff_imp]
      exact fun h3 => absurd (mem_Icc_of_mem_undotted h3).2 (by simp only; linarith)
    · rw [(hz z ⟨hzI.1, hzb⟩).2]
      have h3 : φ z ≤ (b + 1) / 2 := hr' b le_rfl ▸ hφ.strictMono.monotone hzb
      have h4 : 0 ≤ φ z := h0 ▸ hφ.strictMono.monotone hzI.1
      have hSz : ∀ w, (x, y, w) ∈ S.undotted ↔ x ∈ X ∧ y = 0 ∧ w ∈ Icc 0 1 := fun w => by
        rw [hS]
        rfl
      rw [hSz]
      rcases le_total 1 (2 * φ z) with h5 | h5
      · rw [(hz _ ⟨by linarith, by linarith⟩).2]
        tauto
      · rw [or_iff_left_iff_imp.2]
        · exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by linarith, h5⟩⟩
        · intro h6
          have h7 : 2 * φ z = 1 := le_antisymm h5 (sub_nonneg.1 (mem_Icc_of_mem_undotted h6).1)
          rw [h7, sub_self, K.mem_undotted_zero_iff] at h6
          exact ⟨h6.1, h6.2, by simp [h7]⟩
  · rw [h.2, hS', image_empty, empty_union]
    refine image_congr fun Δ hΔ => image_congr fun p hp => ?_
    have h3 := h₂ Δ hΔ p hp
    rw [sub_zero, abs_of_pos (subset_openBox_of_mem_disks hΔ hp).2.2.2.2.1] at h3
    rw [hr' _ (by linarith)]

/-- **The cut of a stack** may be at any height `s`. -/
theorem IsStack.isIsotopic_of_cut {K K' : CubeTangle X Z} (h : K₁.IsStack K₂ K) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (hu : K'.undotted = (fun q => (q.1, q.2.1, s * q.2.2)) '' K₁.undotted ∪
      (fun q => (q.1, q.2.1, 1 - (1 - s) * (1 - q.2.2))) '' K₂.undotted)
    (hd : K'.disks = ((fun q => (q.1, q.2.1, s * q.2.2)) '' ·) '' K₁.disks ∪
      ((fun q => (q.1, q.2.1, 1 - (1 - s) * (1 - q.2.2))) '' ·) '' K₂.disks) : K.IsIsotopic K' := by
  obtain ⟨φ, hφ, h0, h1, hl, hr⟩ := IsPiecewiseDiffeo.exists_bend
    ⟨one_half_pos, one_half_lt_one⟩ hs
  have e₁ : ∀ z ≤ (1 : ℝ), φ (z / 2) = s * z := fun z hz => by
    rw [hl _ (by linarith)]
    ring
  have e₂ : ∀ z, 0 ≤ z → φ ((z + 1) / 2) = 1 - (1 - s) * (1 - z) := fun z hz => by
    rw [hr _ (by linarith)]
    ring
  refine isIsotopic_of_heights hφ h0 h1 (fun b hb => ?_) ?_ ?_
  · rw [Finset.mem_singleton.1 hb]
    exact ⟨⟨one_half_pos, one_half_lt_one⟩, h.isSeam_half⟩
  · rw [hu, h.1]
    simp only [image_union, image_image]
    refine congrArg₂ (· ∪ ·) ?_ ?_ <;> refine image_congr fun p hp => ?_
    · rw [e₁ _ (mem_Icc_of_mem_undotted hp).2]
    · rw [e₂ _ (mem_Icc_of_mem_undotted hp).1]
  · rw [hd, h.2]
    simp only [image_union, image_image]
    refine congrArg₂ (· ∪ ·) ?_ ?_ <;> refine image_congr fun Δ hΔ => image_congr fun p hp => ?_
    · rw [e₁ _ (subset_openBox_of_mem_disks hΔ hp).2.2.2.2.2.le]
    · rw [e₂ _ (subset_openBox_of_mem_disks hΔ hp).2.2.2.2.1.le]

end Kirby.CubeTangle

end
