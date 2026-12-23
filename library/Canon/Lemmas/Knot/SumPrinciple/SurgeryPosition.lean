/-
A closed curve through a surgered surface: its crossings with the two new surfaces.
-/
import Canon.Lemmas.Knot.SumPrinciple.SidePair

/-!
# A closed curve through a surgery

A surface `S` with sides `W_X`, `W_Y` is cut along a disc `D` in `W_X` into two disjoint surfaces
`S₁`, `S₂`, which agree with `S` off a set `N` around the disc.  A closed curve `j` crosses `S`
at the parameters with `cos t = 0`, runs in `W_X` where `cos t < 0`, and passes through the disc
at the parameter `ta`; inside `N` it only runs during a window `(u, v)` around `ta`, in which a
height function `h` increases along it and the curve is on `S₁` exactly at height `-t₀` and on
`S₂` exactly at height `t₀`.  `Knot.IsThroughSurgery` collects these hypotheses.

Then the curve meets each of the two new surfaces twice: `S₁` at `π / 2` and at a parameter
`s₁ < ta` of the window, and `S₂` at a parameter `s₂ > ta` of the window and at `3π / 2`
(`Knot.IsThroughSurgery.exists_crossings`); between `π / 2` and `s₁` it runs in the room of
`S₁`, between `s₂` and `3π / 2` in the room of `S₂`, and the rooms are in position
(`Knot.IsThroughSurgery.isThreeRooms`).
-/

open Set Filter Topology

namespace Knot

/-- A closed curve `j` *through a surgery*: the surface `S` with sides `W_X`, `W_Y` is replaced
by the disjoint surfaces `S₁` (sides `A₁`, `B₁`) and `S₂` (sides `A₂`, `B₂`), which agree with `S`
off `N`; the curve crosses `S` at the parameters with `cos t = 0`, runs through the disc `D` at
the parameter `ta`, and meets `N` in the left half only during the window `(u, v)`, in which it
is on `S₁` exactly at height `h = -t₀` and on `S₂` exactly at height `h = t₀`. -/
structure IsThroughSurgery (S S₁ S₂ N D WX WY A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (h : ℝ → ℝ) (u v ta t₀ : ℝ) : Prop where
  /-- The curve is continuous. -/
  continuous : Continuous j
  /-- The curve is closed. -/
  periodic : Function.Periodic j (2 * Real.pi)
  /-- The two sides of the surface. -/
  sides : IsSidePair S WX WY
  /-- The two sides of the first new surface. -/
  sides₁ : IsSidePair S₁ A₁ B₁
  /-- The two sides of the second new surface. -/
  sides₂ : IsSidePair S₂ A₂ B₂
  /-- The right side of the surface is outside the first room. -/
  right_subset₁ : WY ⊆ B₁
  /-- The right side of the surface is outside the second room. -/
  right_subset₂ : WY ⊆ B₂
  /-- The first new surface is connected. -/
  isPreconnected₁ : IsPreconnected S₁
  /-- The second new surface is connected. -/
  isPreconnected₂ : IsPreconnected S₂
  /-- The new surfaces are disjoint. -/
  disjoint : Disjoint S₁ S₂
  /-- Off `N` the new surfaces make up the old one. -/
  mem_union_iff : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S)
  /-- The disc is connected. -/
  isPreconnected_disc : IsPreconnected D
  /-- The disc misses the new surfaces. -/
  disjoint_disc : Disjoint D (S₁ ∪ S₂)
  /-- The disc reaches the old surface. -/
  nonempty_disc : (D ∩ S).Nonempty
  /-- The curve runs on the left side in the left half of the parameter circle. -/
  mem_left : ∀ t, Real.cos t < 0 → j t ∈ WX
  /-- The curve runs on the right side in the right half of the parameter circle. -/
  mem_right : ∀ t, 0 < Real.cos t → j t ∈ WY
  /-- The curve is on the surface at the two crossing parameters. -/
  mem : ∀ t, Real.cos t = 0 → j t ∈ S
  /-- The window begins after the first crossing. -/
  lt_left : Real.pi / 2 < u
  /-- The window ends before the second crossing. -/
  lt_right : v < 3 * Real.pi / 2
  /-- In the left half the curve is in `N` only during the window. -/
  mem_window : ∀ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), j t ∈ N → t ∈ Ioo u v
  /-- The height increases along the curve during the window. -/
  strictMonoOn : StrictMonoOn h (Ioo u v)
  /-- The parameter of the disc is in the window. -/
  mem_Ioo : ta ∈ Ioo u v
  /-- The height of the disc is zero. -/
  apply_eq_zero : h ta = 0
  /-- The curve passes through the disc. -/
  mem_disc : j ta ∈ D
  /-- The new surfaces are at positive distance from the disc. -/
  pos : 0 < t₀
  /-- During the window the curve is on the first new surface at height `-t₀` only. -/
  mem₁_iff : ∀ t ∈ Ioo u v, j t ∈ S₁ ↔ h t = -t₀
  /-- During the window the curve is on the second new surface at height `t₀` only. -/
  mem₂_iff : ∀ t ∈ Ioo u v, j t ∈ S₂ ↔ h t = t₀
  /-- If the curve enters through the first new surface, it enters the first room. -/
  enter₁ : j (Real.pi / 2) ∈ S₁ → ∀ᶠ t in 𝓝[>] (Real.pi / 2), j t ∈ A₁
  /-- If the curve enters through the second new surface, it enters the second room. -/
  enter₂ : j (Real.pi / 2) ∈ S₂ → ∀ᶠ t in 𝓝[>] (Real.pi / 2), j t ∈ A₂
  /-- If the curve leaves through the first new surface, it leaves the first room. -/
  exit₁ : j (3 * Real.pi / 2) ∈ S₁ → ∀ᶠ t in 𝓝[<] (3 * Real.pi / 2), j t ∈ A₁
  /-- If the curve leaves through the second new surface, it leaves the second room. -/
  exit₂ : j (3 * Real.pi / 2) ∈ S₂ → ∀ᶠ t in 𝓝[<] (3 * Real.pi / 2), j t ∈ A₂

namespace IsThroughSurgery

variable {S S₁ S₂ N D WX WY A₁ B₁ A₂ B₂ T P Q : Set (EuclideanSpace ℝ (Fin 3))}
  {j : ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ → ℝ} {u v ta t₀ : ℝ}

/-- In the open left half of the parameter circle the cosine is negative. -/
theorem cos_neg_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2)) :
    Real.cos t < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])

/-- In the open right half of the parameter circle the cosine is positive. -/
theorem cos_pos_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Ioo (3 * Real.pi / 2) (Real.pi / 2 + 2 * Real.pi)) : 0 < Real.cos t := by
  rw [← Real.cos_sub_two_pi]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The cosine vanishes at `3π / 2`. -/
theorem cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two, neg_zero]

/-- A parameter has a translate by a multiple of the period in the interval
`[π / 2, π / 2 + 2π)`. -/
theorem exists_int_sub_mem_Ico (t : ℝ) :
    ∃ n : ℤ, t - n * (2 * Real.pi) ∈ Ico (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) := by
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t (Real.pi / 2)
  exact ⟨n, by simpa only [zsmul_eq_mul] using hn⟩

variable (hp : IsThroughSurgery S S₁ S₂ N D WX WY A₁ B₁ A₂ B₂ j h u v ta t₀)
include hp

/-- The disc lies outside the first room. -/
theorem disc_subset₁ : D ⊆ B₁ :=
  hp.sides.subset_right_of_inter_nonempty hp.sides₁ hp.right_subset₁ hp.isPreconnected_disc
    (hp.disjoint_disc.mono_right subset_union_left) hp.nonempty_disc

/-- The disc lies outside the second room. -/
theorem disc_subset₂ : D ⊆ B₂ :=
  hp.sides.subset_right_of_inter_nonempty hp.sides₂ hp.right_subset₂ hp.isPreconnected_disc
    (hp.disjoint_disc.mono_right subset_union_right) hp.nonempty_disc

/-- At the two crossing parameters the curve is on one of the new surfaces. -/
theorem mem_union_of_cos_eq_zero {t : ℝ} (ht : t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2))
    (h0 : Real.cos t = 0) : j t ∈ S₁ ∪ S₂ := by
  refine (hp.mem_union_iff _ fun hN => ?_).2 (hp.mem t h0)
  have hw := hp.mem_window t ht hN
  have hneg : Real.cos t < 0 :=
    cos_neg_of_mem_Ioo ⟨hp.lt_left.trans hw.1, hw.2.trans hp.lt_right⟩
  exact absurd h0 hneg.ne

/-- In the open left half the curve meets the new surfaces only during the window. -/
theorem mem_window_of_mem_union {t : ℝ} (ht : t ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2))
    (hj : j t ∈ S₁ ∪ S₂) : t ∈ Ioo u v := by
  by_contra hw
  have hN : j t ∉ N := fun hN => hw (hp.mem_window t ⟨ht.1.le, ht.2.le⟩ hN)
  exact Set.disjoint_left.1 hp.sides.disjoint_left (hp.mem_left t (cos_neg_of_mem_Ioo ht))
    ((hp.mem_union_iff _ hN).1 hj)

/-- A surface that the curve enters to the near side at `π / 2`, while the disc is on the far
side, is met again before the disc. -/
theorem exists_mem_of_enter (hT : IsSidePair T P Q) (hD : D ⊆ Q)
    (henter : ∀ᶠ t in 𝓝[>] (Real.pi / 2), j t ∈ P) :
    ∃ t ∈ Ioo (Real.pi / 2) ta, j t ∈ T := by
  by_contra hcon
  push Not at hcon
  have hta : Real.pi / 2 < ta := hp.lt_left.trans hp.mem_Ioo.1
  have hpre : IsPreconnected (j '' Ioc (Real.pi / 2) ta) :=
    isPreconnected_Ioc.image _ hp.continuous.continuousOn
  have hdisj : Disjoint (j '' Ioc (Real.pi / 2) ta) T := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hT'
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact hcon t ⟨ht.1, hlt⟩ hT'
    · exact Set.disjoint_left.1 hT.disjoint_right (hD hp.mem_disc) hT'
  obtain ⟨t, htP, htI⟩ := (henter.and (Ioc_mem_nhdsGT hta)).exists
  have hsub := hT.subset_left_of_nonempty hpre hdisj ⟨j t, ⟨t, htI, rfl⟩, htP⟩
  exact Set.disjoint_left.1 hT.disjoint (hsub ⟨ta, ⟨hta, le_rfl⟩, rfl⟩) (hD hp.mem_disc)

/-- A surface that the curve leaves from the near side at `3π / 2`, while the disc is on the far
side, is met after the disc. -/
theorem exists_mem_of_exit (hT : IsSidePair T P Q) (hD : D ⊆ Q)
    (hexit : ∀ᶠ t in 𝓝[<] (3 * Real.pi / 2), j t ∈ P) :
    ∃ t ∈ Ioo ta (3 * Real.pi / 2), j t ∈ T := by
  by_contra hcon
  push Not at hcon
  have hta : ta < 3 * Real.pi / 2 := hp.mem_Ioo.2.trans hp.lt_right
  have hpre : IsPreconnected (j '' Ico ta (3 * Real.pi / 2)) :=
    isPreconnected_Ico.image _ hp.continuous.continuousOn
  have hdisj : Disjoint (j '' Ico ta (3 * Real.pi / 2)) T := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hT'
    rcases ht.1.lt_or_eq with hlt | rfl
    · exact hcon t ⟨hlt, ht.2⟩ hT'
    · exact Set.disjoint_left.1 hT.disjoint_right (hD hp.mem_disc) hT'
  obtain ⟨t, htP, htI⟩ := (hexit.and (Ico_mem_nhdsLT hta)).exists
  have hsub := hT.subset_left_of_nonempty hpre hdisj ⟨j t, ⟨t, htI, rfl⟩, htP⟩
  exact Set.disjoint_left.1 hT.disjoint (hsub ⟨ta, ⟨le_rfl, hta⟩, rfl⟩) (hD hp.mem_disc)

/-- **The four crossings.**  The curve enters through the first new surface and meets it again
at a parameter `s₁` of the window before the disc; it meets the second new surface at a
parameter `s₂` of the window after the disc and leaves through it. -/
theorem exists_crossings :
    ∃ s₁ s₂ : ℝ, u < s₁ ∧ s₁ < ta ∧ ta < s₂ ∧ s₂ < v ∧ h s₁ = -t₀ ∧ h s₂ = t₀ ∧
      j (Real.pi / 2) ∈ S₁ ∧ j (3 * Real.pi / 2) ∈ S₂ := by
  have hπ := Real.pi_pos
  have hta₁ : Real.pi / 2 < ta := hp.lt_left.trans hp.mem_Ioo.1
  have hta₂ : ta < 3 * Real.pi / 2 := hp.mem_Ioo.2.trans hp.lt_right
  -- the entrance
  have hin : j (Real.pi / 2) ∈ S₁ ∧ ∃ s₁, u < s₁ ∧ s₁ < ta ∧ h s₁ = -t₀ := by
    rcases hp.mem_union_of_cos_eq_zero ⟨le_rfl, by linarith⟩ Real.cos_pi_div_two with h1 | h2
    · obtain ⟨s, hs, hsS⟩ := hp.exists_mem_of_enter hp.sides₁ hp.disc_subset₁ (hp.enter₁ h1)
      have hw := hp.mem_window_of_mem_union ⟨hs.1, hs.2.trans hta₂⟩ (Or.inl hsS)
      exact ⟨h1, s, hw.1, hs.2, (hp.mem₁_iff s hw).1 hsS⟩
    · obtain ⟨s, hs, hsS⟩ := hp.exists_mem_of_enter hp.sides₂ hp.disc_subset₂ (hp.enter₂ h2)
      have hw := hp.mem_window_of_mem_union ⟨hs.1, hs.2.trans hta₂⟩ (Or.inr hsS)
      have h1 : h s = t₀ := (hp.mem₂_iff s hw).1 hsS
      have h2 : h s < h ta := hp.strictMonoOn hw hp.mem_Ioo hs.2
      rw [hp.apply_eq_zero, h1] at h2
      exact absurd hp.pos (not_lt.2 h2.le)
  -- the exit
  have hout : j (3 * Real.pi / 2) ∈ S₂ ∧ ∃ s₂, ta < s₂ ∧ s₂ < v ∧ h s₂ = t₀ := by
    rcases hp.mem_union_of_cos_eq_zero ⟨by linarith, le_rfl⟩ cos_three_pi_div_two with h1 | h2
    · obtain ⟨s, hs, hsS⟩ := hp.exists_mem_of_exit hp.sides₁ hp.disc_subset₁ (hp.exit₁ h1)
      have hw := hp.mem_window_of_mem_union ⟨hta₁.trans hs.1, hs.2⟩ (Or.inl hsS)
      have h1 : h s = -t₀ := (hp.mem₁_iff s hw).1 hsS
      have h2 : h ta < h s := hp.strictMonoOn hp.mem_Ioo hw hs.1
      rw [hp.apply_eq_zero, h1] at h2
      exact absurd hp.pos (not_lt.2 (by linarith))
    · obtain ⟨s, hs, hsS⟩ := hp.exists_mem_of_exit hp.sides₂ hp.disc_subset₂ (hp.exit₂ h2)
      have hw := hp.mem_window_of_mem_union ⟨hta₁.trans hs.1, hs.2⟩ (Or.inr hsS)
      exact ⟨h2, s, hs.1, hw.2, (hp.mem₂_iff s hw).1 hsS⟩
  obtain ⟨h1, s₁, hs₁, hs₁', hh₁⟩ := hin
  obtain ⟨h2, s₂, hs₂, hs₂', hh₂⟩ := hout
  exact ⟨s₁, s₂, hs₁, hs₁', hs₂, hs₂', hh₁, hh₂, h1, h2⟩

/-- The rooms of the two new surfaces are in position in the left side of the old surface. -/
theorem isThreeRooms : IsThreeRooms WX WY A₁ B₁ A₂ B₂ := by
  obtain ⟨s₁, s₂, -, -, -, -, -, -, h1, h2⟩ := hp.exists_crossings
  exact hp.sides.isThreeRooms hp.sides₁ hp.sides₂ hp.isPreconnected₁ hp.isPreconnected₂
    hp.disjoint ⟨_, h1, hp.mem _ Real.cos_pi_div_two⟩ ⟨_, h2, hp.mem _ cos_three_pi_div_two⟩
    hp.right_subset₁ hp.right_subset₂

/-- The first new surface lies outside the second room. -/
theorem subset₁ : S₁ ⊆ B₂ := by
  obtain ⟨s₁, s₂, -, -, -, -, -, -, h1, -⟩ := hp.exists_crossings
  exact hp.sides.subset_right_of_inter_nonempty hp.sides₂ hp.right_subset₂ hp.isPreconnected₁
    hp.disjoint ⟨_, h1, hp.mem _ Real.cos_pi_div_two⟩

/-- The second new surface lies outside the first room. -/
theorem subset₂ : S₂ ⊆ B₁ := by
  obtain ⟨s₁, s₂, -, -, -, -, -, -, -, h2⟩ := hp.exists_crossings
  exact hp.sides.subset_right_of_inter_nonempty hp.sides₁ hp.right_subset₁ hp.isPreconnected₂
    hp.disjoint.symm ⟨_, h2, hp.mem _ cos_three_pi_div_two⟩

/-- **The crossings with the first new surface**, in one period: the entrance and the parameter
of the window at height `-t₀`. -/
theorem mem₁_iff_of_mem_Ico {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo u v) (hh₁ : h s₁ = -t₀) {t : ℝ}
    (ht : t ∈ Ico (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi)) :
    j t ∈ S₁ ↔ t = Real.pi / 2 ∨ t = s₁ := by
  obtain ⟨s₁', s₂, -, -, -, -, -, -, h1, h2⟩ := hp.exists_crossings
  constructor
  · intro hj
    rcases ht.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    rcases lt_trichotomy t (3 * Real.pi / 2) with h3 | h3 | h3
    · have hw := hp.mem_window_of_mem_union ⟨h0, h3⟩ (Or.inl hj)
      exact Or.inr (hp.strictMonoOn.injOn hw hs₁ (((hp.mem₁_iff t hw).1 hj).trans hh₁.symm))
    · rw [h3] at hj
      exact absurd h2 (Set.disjoint_left.1 hp.disjoint hj)
    · exact absurd hj (Set.disjoint_left.1 hp.sides₁.disjoint_right
        (hp.right_subset₁ (hp.mem_right t (cos_pos_of_mem_Ioo ⟨h3, ht.2⟩))))
  · rintro (rfl | rfl)
    · exact h1
    · exact (hp.mem₁_iff _ hs₁).2 hh₁

/-- **The crossings with the second new surface**, in one period: the parameter of the window
at height `t₀` and the exit. -/
theorem mem₂_iff_of_mem_Ico {s₂ : ℝ} (hs₂ : s₂ ∈ Ioo u v) (hh₂ : h s₂ = t₀) {t : ℝ}
    (ht : t ∈ Ico (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi)) :
    j t ∈ S₂ ↔ t = s₂ ∨ t = 3 * Real.pi / 2 := by
  obtain ⟨s₁, s₂', -, -, -, -, -, -, h1, h2⟩ := hp.exists_crossings
  constructor
  · intro hj
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0] at hj
      exact absurd hj (Set.disjoint_left.1 hp.disjoint h1)
    rcases lt_trichotomy t (3 * Real.pi / 2) with h3 | h3 | h3
    · have hw := hp.mem_window_of_mem_union ⟨h0, h3⟩ (Or.inr hj)
      exact Or.inl (hp.strictMonoOn.injOn hw hs₂ (((hp.mem₂_iff t hw).1 hj).trans hh₂.symm))
    · exact Or.inr h3
    · exact absurd hj (Set.disjoint_left.1 hp.sides₂.disjoint_right
        (hp.right_subset₂ (hp.mem_right t (cos_pos_of_mem_Ioo ⟨h3, ht.2⟩))))
  · rintro (rfl | rfl)
    · exact (hp.mem₂_iff _ hs₂).2 hh₂
    · exact h2

/-- Between the entrance and its second crossing with the first new surface the curve runs in
the first room. -/
theorem mem_room₁ {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo u v) (hh₁ : h s₁ = -t₀) {t : ℝ}
    (ht : t ∈ Ioo (Real.pi / 2) s₁) : j t ∈ A₁ := by
  have hπ := Real.pi_pos
  obtain ⟨s₁', s₂, -, -, -, -, -, -, h1, -⟩ := hp.exists_crossings
  have hs : Real.pi / 2 < s₁ := hp.lt_left.trans hs₁.1
  have hpre : IsPreconnected (j '' Ioo (Real.pi / 2) s₁) :=
    isPreconnected_Ioo.image _ hp.continuous.continuousOn
  have hdisj : Disjoint (j '' Ioo (Real.pi / 2) s₁) S₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hS
    have hr' : r ∈ Ico (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) :=
      ⟨hr.1.le, by linarith [hr.2, hs₁.2, hp.lt_right]⟩
    rcases (hp.mem₁_iff_of_mem_Ico hs₁ hh₁ hr').1 hS with h0 | h0
    · exact absurd h0 hr.1.ne'
    · exact absurd h0 hr.2.ne
  obtain ⟨r, hrA, hrI⟩ := ((hp.enter₁ h1).and (Ioo_mem_nhdsGT hs)).exists
  exact hp.sides₁.subset_left_of_nonempty hpre hdisj ⟨j r, ⟨r, hrI, rfl⟩, hrA⟩ ⟨t, ht, rfl⟩

/-- Between its first crossing with the second new surface and the exit the curve runs in the
second room. -/
theorem mem_room₂ {s₂ : ℝ} (hs₂ : s₂ ∈ Ioo u v) (hh₂ : h s₂ = t₀) {t : ℝ}
    (ht : t ∈ Ioo s₂ (3 * Real.pi / 2)) : j t ∈ A₂ := by
  have hπ := Real.pi_pos
  obtain ⟨s₁, s₂', -, -, -, -, -, -, -, h2⟩ := hp.exists_crossings
  have hs : s₂ < 3 * Real.pi / 2 := hs₂.2.trans hp.lt_right
  have hpre : IsPreconnected (j '' Ioo s₂ (3 * Real.pi / 2)) :=
    isPreconnected_Ioo.image _ hp.continuous.continuousOn
  have hdisj : Disjoint (j '' Ioo s₂ (3 * Real.pi / 2)) S₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hS
    have hr' : r ∈ Ico (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) :=
      ⟨by linarith [hr.1, hs₂.1, hp.lt_left], by linarith [hr.2]⟩
    rcases (hp.mem₂_iff_of_mem_Ico hs₂ hh₂ hr').1 hS with h0 | h0
    · exact absurd h0 hr.1.ne'
    · exact absurd h0 hr.2.ne
  obtain ⟨r, hrA, hrI⟩ := ((hp.exit₂ h2).and (Ioo_mem_nhdsLT hs)).exists
  exact hp.sides₂.subset_left_of_nonempty hpre hdisj ⟨j r, ⟨r, hrI, rfl⟩, hrA⟩ ⟨t, ht, rfl⟩

/-- **The parameters of the first new surface**: the curve meets it only at the entrance and at
the parameter of the window at height `-t₀`, up to multiples of the period. -/
theorem exists_int_of_mem₁ {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo u v) (hh₁ : h s₁ = -t₀) {t : ℝ}
    (ht : j t ∈ S₁) :
    ∃ n : ℤ, t = Real.pi / 2 + n * (2 * Real.pi) ∨ t = s₁ + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := exists_int_sub_mem_Ico t
  have hper : j (t - n * (2 * Real.pi)) = j t := (hp.periodic.int_mul n).sub_eq t
  rw [← hper] at ht
  rcases (hp.mem₁_iff_of_mem_Ico hs₁ hh₁ hn).1 ht with h0 | h0
  · exact ⟨n, Or.inl (by linarith)⟩
  · exact ⟨n, Or.inr (by linarith)⟩

/-- **The parameters of the second new surface**: the curve meets it only at the parameter of
the window at height `t₀` and at the exit, up to multiples of the period. -/
theorem exists_int_of_mem₂ {s₂ : ℝ} (hs₂ : s₂ ∈ Ioo u v) (hh₂ : h s₂ = t₀) {t : ℝ}
    (ht : j t ∈ S₂) :
    ∃ n : ℤ, t = s₂ + n * (2 * Real.pi) ∨ t = 3 * Real.pi / 2 + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := exists_int_sub_mem_Ico t
  have hper : j (t - n * (2 * Real.pi)) = j t := (hp.periodic.int_mul n).sub_eq t
  rw [← hper] at ht
  rcases (hp.mem₂_iff_of_mem_Ico hs₂ hh₂ hn).1 ht with h0 | h0
  · exact ⟨n, Or.inl (by linarith)⟩
  · exact ⟨n, Or.inr (by linarith)⟩

end IsThroughSurgery

end Knot
