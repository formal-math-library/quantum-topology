/-
Round circles about real points in discs with a row of round holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowMap

/-!
# Circles between the holes of a row

A round circle about a real point in a disc with a row of holes leaves two discs with a row of
holes: its inside, and its outside, in which the disc bounded by the circle is one more hole.  A map
of the inside and one of the outside fit together.  So rows of holes with a circle are carried to
each other when the circles separate the same holes.

## Main results

* `FurtherTheorems.MaximalMarkings.IsHoleRow.inner`: the inside.
* `FurtherTheorems.MaximalMarkings.IsHoleRow.outer`: the outside.
* `FurtherTheorems.MaximalMarkings.IsHoleRow.exists_isHoleMap_circle`: the map of rows with a circle.
-/

open Metric Set BordismPresentation

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {x R x' R' b r b' r' : ℝ} {t : Finset ℝ} {ρ ρ' σ : ℝ → ℝ}

namespace IsHoleRow

/-- A circle about a real point between the holes keeps away from them. -/
theorem bounds (h : IsHoleRow x R t ρ) (hr : 0 < r)
    (hs : sphere (b : ℂ) r ⊆ openRowDisc x R t ρ) :
    |b - x| + r < R ∧ ∀ y ∈ t, |y - b| + ρ y < r ∨ r + ρ y < |y - b| := by
  have hm : ∀ s : ℝ, |s| = r → |b + s - x| < R ∧ ∀ y ∈ t, ρ y < |b + s - y| := by
    intro s hs'
    have := hs (show ((b + s : ℝ) : ℂ) ∈ sphere (b : ℂ) r by
      rw [mem_sphere, dist_ofReal, add_sub_cancel_left, hs'])
    simpa only [openRowDisc, mem_sdiff, mem_ball, dist_ofReal, mem_iUnion, mem_closedBall,
      exists_prop, not_exists, not_and, not_le] using this
  obtain ⟨h₁, h₂⟩ := hm r (abs_of_pos hr)
  obtain ⟨h₃, h₄⟩ := hm (-r) (by rw [abs_neg, abs_of_pos hr])
  refine ⟨?_, fun y hy => ?_⟩
  · rw [abs_lt] at h₁ h₃
    rcases abs_cases (b - x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · have h₅ := h₂ y hy
    have h₆ := h₄ y hy
    have hρ := h.pos y hy
    rw [lt_abs] at h₅ h₆
    rcases abs_cases (y - b) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      rcases h₅ with h₅ | h₅ <;> rcases h₆ with h₆ | h₆ <;>
        first | (left; linarith) | (right; linarith)

/-- Fewer holes. -/
theorem mono (h : IsHoleRow x R t ρ) {s : Finset ℝ} (hs : s ⊆ t) : IsHoleRow x R s ρ :=
  ⟨h.radius_pos, fun y hy => h.pos y (hs hy), fun y hy => h.inside y (hs hy),
    fun y hy z hz => h.disjoint y (hs hy) z (hs hz)⟩

/-- The holes inside a circle. -/
theorem inner (h : IsHoleRow x R t ρ) (hr : 0 < r) (hs : sphere (b : ℂ) r ⊆ openRowDisc x R t ρ) :
    IsHoleRow b r (t.filter fun y => |y - b| < r) ρ := by
  have hsub := Finset.filter_subset (fun y => |y - b| < r) t
  refine ⟨hr, fun y hy => h.pos y (hsub hy), fun y hy => ?_,
    fun y hy z hz => h.disjoint y (hsub hy) z (hsub hz)⟩
  obtain ⟨hyt, hyb⟩ := Finset.mem_filter.1 hy
  exact ((h.bounds hr hs).2 y hyt).resolve_right fun h' => by linarith [h.pos y hyt]

/-- The holes outside a circle, and the disc which it bounds. -/
theorem outer (h : IsHoleRow x R t ρ) (hr : 0 < r) (hs : sphere (b : ℂ) r ⊆ openRowDisc x R t ρ) :
    IsHoleRow x R (insert b (t.filter fun y => r < |y - b|)) (Function.update ρ b r) := by
  have hu : ∀ y ∈ t.filter fun y => r < |y - b|, y ∈ t ∧ r + ρ y < |y - b| ∧
      Function.update ρ b r y = ρ y := fun y hy => by
    obtain ⟨hyt, hyb⟩ := Finset.mem_filter.1 hy
    refine ⟨hyt, ((h.bounds hr hs).2 y hyt).resolve_left fun h' => by linarith [h.pos y hyt],
      Function.update_of_ne ?_ _ _⟩
    rintro rfl
    rw [sub_self, abs_zero] at hyb
    linarith
  refine ⟨h.radius_pos, fun y hy => ?_, fun y hy => ?_, fun y hy z hz hyz => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · rwa [Function.update_self]
    · rw [(hu y hy).2.2]
      exact h.pos y (hu y hy).1
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [Function.update_self]
      exact (h.bounds hr hs).1
    · rw [(hu y hy).2.2]
      exact h.inside y (hu y hy).1
  · rcases Finset.mem_insert.1 hy with rfl | hy <;> rcases Finset.mem_insert.1 hz with rfl | hz
    · exact absurd rfl hyz
    · rw [Function.update_self, (hu z hz).2.2, abs_sub_comm]
      exact (hu z hz).2.1
    · rw [Function.update_self, (hu y hy).2.2, add_comm]
      exact (hu y hy).2.1
    · rw [(hu y hy).2.2, (hu z hz).2.2]
      exact h.disjoint y (hu y hy).1 z (hu z hz).1 hyz

/-- **Rows of holes with a round circle.**  Two rows of holes in the same order, each with a round
circle about a real point, are carried to each other if the circles separate the same holes. -/
theorem exists_isHoleMap_circle (h : IsHoleRow x R t ρ) (h' : IsHoleRow x' R' (t.image σ) ρ')
    (hσ : StrictMonoOn σ t) (hr : 0 < r) (hs : sphere (b : ℂ) r ⊆ openRowDisc x R t ρ)
    (hr' : 0 < r') (hs' : sphere (b' : ℂ) r' ⊆ openRowDisc x' R' (t.image σ) ρ')
    (hb : ∀ y ∈ t, (|y - b| < r ↔ |σ y - b'| < r') ∧ (r < |y - b| → (y < b ↔ σ y < b'))) :
    ∃ T : ℂ ≃ₜ ℂ, IsHoleMap x R t ρ x' R' ρ' σ T ∧
      (∀ z, (dist (T z) b' ≤ r' ↔ dist z b ≤ r) ∧ (dist (T z) b' < r' ↔ dist z b < r)) ∧
      T (b - r * Complex.I) = b' - r' * Complex.I := by
  have hne : ∀ {y b r : ℝ}, 0 < r → r < |y - b| → y ≠ b := by
    rintro y _ r hr hy rfl
    rw [sub_self, abs_zero] at hy
    exact lt_asymm hr hy
  have hpos : ∀ y ∈ t, 0 < ρ y := h.pos
  have hex : ∀ y ∈ t, r < |y - b| → r' < |σ y - b'| := fun y hy hyb => by
    have hm := Finset.mem_image_of_mem σ hy
    have := h'.pos _ hm
    rcases (h'.bounds hr' hs').2 _ hm with h₁ | h₁
    · linarith [(hb y hy).1.2 (by linarith)]
    · linarith
  -- the map outside the circle
  obtain ⟨To, hTo⟩ := (h.outer hr hs).exists_isHoleMap (σ := Function.update σ b b')
    ((h'.outer hr' hs').mono (by
      rw [Finset.image_subset_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [Function.update_self]
        exact Finset.mem_insert_self _ _
      · obtain ⟨hyt, hyb⟩ := Finset.mem_filter.1 hy
        rw [Function.update_of_ne (hne hr hyb)]
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem σ hyt, hex y hyt hyb⟩)))
    (by
      intro y hy z hz hyz
      rcases Finset.mem_insert.1 hy with rfl | hy <;> rcases Finset.mem_insert.1 hz with rfl | hz
      · exact absurd hyz (lt_irrefl _)
      · obtain ⟨hzt, hzb⟩ := Finset.mem_filter.1 hz
        rw [Function.update_self, Function.update_of_ne (hne hr hzb)]
        exact (not_lt.1 fun h => lt_asymm hyz (((hb z hzt).2 hzb).2 h)).lt_of_ne
          (hne hr' (hex z hzt hzb)).symm
      · obtain ⟨hyt, hyb⟩ := Finset.mem_filter.1 hy
        rw [Function.update_self, Function.update_of_ne (hne hr hyb)]
        exact ((hb y hyt).2 hyb).1 hyz
      · obtain ⟨hyt, hyb⟩ := Finset.mem_filter.1 hy
        obtain ⟨hzt, hzb⟩ := Finset.mem_filter.1 hz
        rw [Function.update_of_ne (hne hr hyb), Function.update_of_ne (hne hr hzb)]
        exact hσ hyt hzt hyz)
  -- the map inside
  obtain ⟨Ti, hTi⟩ := (h.inner hr hs).exists_isHoleMap (σ := σ)
    ((h'.inner hr' hs').mono (by
      rw [Finset.image_subset_iff]
      intro y hy
      obtain ⟨hyt, hyb⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem σ hyt, (hb y hyt).1.1 hyb⟩))
    (hσ.mono (Finset.filter_subset _ _))
  -- both are affine on the circle
  obtain ⟨L, hL, hLz⟩ : ∃ L : ℂ ≃ₜ ℂ, IsAxial L ∧ ∀ z : ℂ, L z = b' + (r' / r : ℝ) * (z - b) :=
    ⟨_, isAxial_axialAffine (div_pos hr' hr) (q := b' - r' / r * b), fun z => by
      rw [axialAffine_apply]
      push_cast
      ring⟩
  have hoL : ∀ z : ℂ, dist z b ≤ r → To z = L z := fun z hz => by
    have := hTo.hole b (Finset.mem_insert_self _ _) z (by rwa [Function.update_self])
    rwa [Function.update_self, Function.update_self, Function.update_self, ← hLz] at this
  have hiL : ∀ z : ℂ, r ≤ dist z b → Ti z = L z := fun z hz => by rw [hTi.outside z hz, hLz]
  set T := Ti.trans (L.symm.trans To) with hT
  have h₁ : ∀ z : ℂ, r ≤ dist z b → T z = To z := fun z hz => by
    rw [hT, Homeomorph.trans_apply, Homeomorph.trans_apply, hiL z hz, L.symm_apply_apply]
  have h₂ : ∀ z : ℂ, dist z b ≤ r → T z = Ti z := fun z hz => by
    rw [hT, Homeomorph.trans_apply, Homeomorph.trans_apply, hoL, L.apply_symm_apply]
    rw [← (dist_apply_iff (T := L) hr hr' (.inl fun z _ => hLz z) _).1, L.apply_symm_apply]
    exact (dist_apply_iff hr hr' (.inr hTi.outside) z).1.2 hz
  refine ⟨T, ⟨hTi.isAxial.trans (hL.symm.trans hTo.isAxial), fun z hz => ?_, fun y hy z hz => ?_⟩,
    fun z => ?_, ?_⟩
  · rw [h₁, hTo.outside z hz]
    have := dist_triangle z b x
    rw [dist_ofReal] at this
    linarith [(h.bounds hr hs).1]
  · rcases (h.bounds hr hs).2 y hy with hyb | hyb
    · have := dist_triangle z y b
      rw [dist_ofReal] at this
      rw [h₂ z (by linarith)]
      exact hTi.hole y (Finset.mem_filter.2 ⟨hy, by linarith [hpos y hy]⟩) z hz
    · have := dist_triangle_left (y : ℂ) b z
      rw [dist_ofReal] at this
      have hyb' : r < |y - b| := by linarith [hpos y hy]
      have := hTo.hole y (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hy, hyb'⟩)) z
        (by rwa [Function.update_of_ne (hne hr hyb')])
      rwa [Function.update_of_ne (hne hr hyb'), Function.update_of_ne (hne hr hyb'),
        Function.update_of_ne (hne hr' (hex y hy hyb')), ← h₁ z (by linarith)] at this
  · rcases le_total (dist z b) r with hz | hz
    · rw [h₂ z hz]
      exact dist_apply_iff hr hr' (.inr hTi.outside) z
    · rw [h₁ z hz]
      exact dist_apply_iff hr hr' (.inl fun z hz => (hoL z hz).trans (hLz z)) z
  · have hz : dist (b - r * Complex.I) (b : ℂ) = r := by simp [abs_of_pos hr]
    rw [h₁ _ hz.ge, hoL _ hz.le, hLz]
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    push_cast
    field_simp
    ring

end IsHoleRow

end FurtherTheorems.MaximalMarkings
