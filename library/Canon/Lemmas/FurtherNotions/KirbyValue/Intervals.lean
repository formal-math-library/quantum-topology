/-
Open periodic sets of real numbers with sharp ends.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.ArcSystem

/-!
# Open periodic sets of real numbers with sharp ends

An open periodic set of real numbers whose points do not accumulate from both sides at a point
outside is, up to integers, a finite disjoint union of intervals, and so is its closure.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_intervals`.
-/

open Set Function Filter Topology FurtherNotions.RelativeHandlebody.OneHandlebody

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- **Open periodic sets with sharp ends** are finite unions of intervals, up to integers. -/
theorem exists_intervals {U : Set ℝ} (hU : IsOpen U) (hper : ∀ (x : ℝ) (m : ℤ), x + m ∈ U ↔ x ∈ U)
    (hne : U ≠ univ) (hloc : ∀ x ∉ U, ∃ e, (∀ᶠ y in side e x, y ∉ U) ∧
      ((∀ᶠ y in side (!e) x, y ∈ U) ∨ ∀ᶠ y in side (!e) x, y ∉ U)) :
    ∃ (A : Set ℝ) (b : ℝ → ℝ), A.Finite ∧
      (∀ a ∈ A, a < b a ∧ a ∉ U ∧ b a ∉ U ∧ Ioo a (b a) ⊆ U) ∧
      (∀ x ∈ closure U, ∃ a ∈ A, ∃ m : ℤ, x + m ∈ Icc a (b a)) ∧
      ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ Icc a (b a), ∀ m : ℤ, x + m ∈ Icc a' (b a') → a = a' ∧ m = 0 := by
  have hper' : ∀ (x : ℝ) (m : ℤ), x + m ∈ Uᶜ ↔ x ∈ Uᶜ := fun x m => (hper x m).not
  have hne' : Uᶜ.Nonempty := nonempty_compl.2 hne
  -- the intervals start at the points of `A`
  let A : Set ℝ := {a | a ∈ Ico 0 1 ∧ a ∉ U ∧ ∀ᶠ y in 𝓝[>] a, y ∈ U}
  have hgap : ∀ a, ∃ b, a ∈ A → a < b ∧ b ∉ U ∧ Ioo a b ⊆ U := fun a => by
    by_cases ha : a ∈ A
    swap
    · exact ⟨0, fun h => absurd h ha⟩
    obtain ⟨u, hu, hau⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ha.2.2
    have hu : a < u := hu
    obtain ⟨a', h1, b, h2, h3, h4, h5⟩ := exists_gap hU.isClosed_compl hper' hne'
      (y := (a + u) / 2) (not_not.2 (hau ⟨by linarith, by linarith⟩))
    obtain rfl : a' = a := by
      refine le_antisymm ?_ ?_ <;> by_contra! h6
      · exact h1 (hau ⟨h6, by linarith⟩)
      · exact h5 a ⟨h6, by linarith⟩ ha.2.1
    exact ⟨b, fun _ => ⟨h3.trans h4, h2, fun z hz => not_not.1 (h5 z hz)⟩⟩
  choose b hb using hgap
  have huniq : ∀ {a a₁ b₁ : ℝ}, a ∈ A → a₁ ∉ U → b₁ ∉ U → Ioo a₁ b₁ ⊆ U → ∀ {y : ℝ} {m : ℤ},
      y ∈ Ioo a₁ b₁ → y + m ∈ Ioo a (b a) → a = a₁ + m ∧ b a = b₁ + m :=
    fun ha h1 h2 h3 _ _ hy hy' =>
    eq_add_of_gap hper' h1 h2 (fun z hz => not_not.2 (h3 hz)) ha.2.1 (hb _ ha).2.1
      (fun z hz => not_not.2 ((hb _ ha).2.2 hz)) hy hy'
  refine ⟨A, b, ?_, fun a ha => ⟨(hb a ha).1, ha.2.1, (hb a ha).2⟩, fun x hx => ?_,
    fun a ha a' ha' x hx m hm => ?_⟩
  · -- the starts do not accumulate
    by_contra hinf
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun a ha => Ico_subset_Icc_self ha.1
    rw [accPt_iff_frequently_nhdsNE, ← nhdsLT_sup_nhdsGT, frequently_sup] at hx
    obtain ⟨d, hd⟩ : ∃ d, ∃ᶠ a in side d x, a ∈ A := by
      rcases hx with hx | hx
      exacts [⟨true, hx⟩, ⟨false, hx⟩]
    have hout : ∀ d, (∀ᶠ y in side d x, y ∉ U) → ∀ᶠ a in side d x, a ∉ A := fun d h => by
      have h' : ∀ᶠ a in side d x, ∀ᶠ y in 𝓝 a, y ∉ U := by
        cases d
        · filter_upwards [eventually_eventually_nhdsWithin.2 h,
            (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with a ha hxa
          rwa [isOpen_Ioi.nhdsWithin_eq hxa] at ha
        · filter_upwards [eventually_eventually_nhdsWithin.2 h,
            (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)] with a ha hxa
          rwa [isOpen_Iio.nhdsWithin_eq hxa] at ha
      filter_upwards [h'] with a ha haA
      obtain ⟨y, h1, h2⟩ := (haA.2.2.and (nhdsWithin_le_nhds ha)).exists
      exact h2 h1
    have hin : ∀ d, (∀ᶠ y in side d x, y ∈ U) → ∀ᶠ a in side d x, a ∉ A := fun d h =>
      h.mono fun a ha haA => haA.2.1 ha
    refine hd ?_
    by_cases hxU : x ∈ U
    · exact hin d (side_le d x (hU.mem_nhds hxU))
    obtain ⟨e, h1, h2⟩ := hloc x hxU
    rcases eq_or_ne d e with rfl | hde
    · exact hout d h1
    · obtain rfl : d = !e := Bool.eq_not_of_ne hde
      exact h2.elim (hin _) (hout _)
  · -- the interval of a point
    obtain ⟨a₁, ha₁, b₁, hb₁, hab, hsub, hx₁⟩ : ∃ a₁ ∉ U, ∃ b₁ ∉ U, a₁ < b₁ ∧ Ioo a₁ b₁ ⊆ U ∧
        x ∈ Icc a₁ b₁ := by
      by_cases hxU : x ∈ U
      · obtain ⟨a₁, h1, b₁, h2, h3, h4, h5⟩ := exists_gap hU.isClosed_compl hper' hne'
          (not_not.2 hxU)
        exact ⟨a₁, h1, b₁, h2, h3.trans h4, fun z hz => not_not.1 (h5 z hz), h3.le, h4.le⟩
      obtain ⟨e, h1, h2⟩ := hloc x hxU
      have h3 : ∀ᶠ y in side (!e) x, y ∈ U := by
        refine h2.resolve_right fun h2 => ?_
        have h4 : ∀ᶠ y in 𝓝[≠] x, y ∉ U := by
          rw [← nhdsLT_sup_nhdsGT, eventually_sup]
          cases e
          exacts [⟨h2, h1⟩, ⟨h1, h2⟩]
        have h5 : ∀ᶠ y in 𝓝 x, y ∉ U := by
          rw [← nhdsNE_sup_pure, eventually_sup]
          exact ⟨h4, hxU⟩
        obtain ⟨y, h6, h7⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually h5).exists
        exact h7 h6
      clear h1 h2
      cases e
      · obtain ⟨u, hu, hux⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h3
        have hu : u < x := hu
        obtain ⟨a₁, h1, b₁, h2, h3, h4, h5⟩ := exists_gap hU.isClosed_compl hper' hne'
          (y := (u + x) / 2) (not_not.2 (hux ⟨by linarith, by linarith⟩))
        obtain rfl : b₁ = x := by
          refine le_antisymm ?_ ?_ <;> by_contra! h6
          · exact h5 x ⟨by linarith, h6⟩ hxU
          · exact h2 (hux ⟨by linarith, h6⟩)
        exact ⟨a₁, h1, b₁, h2, h3.trans h4, fun z hz => not_not.1 (h5 z hz), (h3.trans h4).le,
          le_rfl⟩
      · obtain ⟨u, hu, hux⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
        have hu : x < u := hu
        obtain ⟨a₁, h1, b₁, h2, h3, h4, h5⟩ := exists_gap hU.isClosed_compl hper' hne'
          (y := (x + u) / 2) (not_not.2 (hux ⟨by linarith, by linarith⟩))
        obtain rfl : a₁ = x := by
          refine le_antisymm ?_ ?_ <;> by_contra! h6
          · exact h1 (hux ⟨h6, by linarith⟩)
          · exact h5 x ⟨h6, by linarith⟩ hxU
        exact ⟨a₁, h1, b₁, h2, h3.trans h4, fun z hz => not_not.1 (h5 z hz), le_rfl,
          (h3.trans h4).le⟩
    have h1 := Int.floor_le a₁
    have h2 := Int.lt_floor_add_one a₁
    have ha : a₁ + (-⌊a₁⌋ : ℤ) ∈ A := by
      refine ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, (hper _ _).not.2 ha₁, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show a₁ + (-⌊a₁⌋ : ℤ) < b₁ + (-⌊a₁⌋ : ℤ) by linarith)]
        with y hy
      rw [← hper y ⌊a₁⌋]
      have h3 := hy.1
      have h4 := hy.2
      push_cast at h3 h4
      exact hsub ⟨by linarith, by linarith⟩
    generalize -⌊a₁⌋ = m at ha
    have h3 := (hb _ ha).1
    have h4 : a₁ < min (b (a₁ + m) - m) b₁ := lt_min (by linarith) hab
    have h5 := min_le_left (b (a₁ + m) - m) b₁
    have h6 := min_le_right (b (a₁ + m) - m) b₁
    obtain ⟨-, h7⟩ := huniq ha ha₁ hb₁ hsub (y := (a₁ + min (b (a₁ + m) - m) b₁) / 2) (m := m)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    exact ⟨_, ha, m, by linarith [hx₁.1], by linarith [hx₁.2]⟩
  · -- the intervals are disjoint
    obtain ⟨hab, hbU, hsub⟩ := hb a ha
    obtain ⟨hab', hbU', hsub'⟩ := hb a' ha'
    have hzero : a' = a + m → a = a' ∧ m = 0 := fun h => by
      obtain rfl : m = 0 := by
        have h2 : (m : ℝ) < 1 := by linarith [ha.1.1, ha'.1.2]
        have h3 : (-1 : ℝ) < m := by linarith [ha.1.2, ha'.1.1]
        have h4 : m < 1 := by exact_mod_cast h2
        have h5 : -1 < m := by exact_mod_cast h3
        omega
      exact ⟨by simp [h], rfl⟩
    have hR : ∀ {a₁ b₁ : ℝ} {k : ℤ}, a₁ < b₁ → Ioo a₁ b₁ ⊆ U → x + k = a₁ → ∀ᶠ y in 𝓝[>] x, y ∈ U :=
      fun {a₁ b₁ k} h1 h2 h3 => by
        filter_upwards [Ioo_mem_nhdsGT (show x < b₁ - k by linarith)] with y hy
        exact (hper y k).1 (h2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hL : ∀ {a₁ b₁ : ℝ} {k : ℤ}, a₁ < b₁ → Ioo a₁ b₁ ⊆ U → x + k = b₁ → ∀ᶠ y in 𝓝[<] x, y ∈ U :=
      fun {a₁ b₁ k} h1 h2 h3 => by
        filter_upwards [Ioo_mem_nhdsLT (show a₁ - k < x by linarith)] with y hy
        exact (hper y k).1 (h2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    by_cases hxU : x ∈ U
    · have h1 : ∀ {a₁ b₁ y : ℝ}, a₁ ∉ U → b₁ ∉ U → y ∈ U → y ∈ Icc a₁ b₁ → y ∈ Ioo a₁ b₁ :=
        fun h1 h2 h3 h4 => ⟨lt_of_le_of_ne h4.1 fun h => h1 (h ▸ h3),
          lt_of_le_of_ne h4.2 fun h => h2 (h ▸ h3)⟩
      exact hzero (huniq ha' ha.2.1 hbU hsub (h1 ha.2.1 hbU hxU hx)
        (h1 ha'.2.1 hbU' ((hper x m).2 hxU) hm)).1
    have hLR : ¬((∀ᶠ y in 𝓝[<] x, y ∈ U) ∧ ∀ᶠ y in 𝓝[>] x, y ∈ U) := by
      rintro ⟨h1, h2⟩
      obtain ⟨e, h3, -⟩ := hloc x hxU
      cases e
      · exact ((h2.and h3).exists).elim fun y h => h.2 h.1
      · exact ((h1.and h3).exists).elim fun y h => h.2 h.1
    have hend : ∀ {a₁ b₁ y : ℝ}, Ioo a₁ b₁ ⊆ U → y ∉ U → y ∈ Icc a₁ b₁ → y = a₁ ∨ y = b₁ :=
      fun {a₁ b₁ y} h1 h2 h3 => by
        by_contra! h4
        exact h2 (h1 ⟨lt_of_le_of_ne h3.1 h4.1.symm, lt_of_le_of_ne h3.2 h4.2⟩)
    rcases hend hsub hxU hx with h1 | h1 <;>
      rcases hend hsub' ((hper x m).not.2 hxU) hm with h2 | h2
    · exact hzero (by rw [← h1, h2])
    · exact absurd ⟨hL hab' hsub' h2, hR (k := 0) hab hsub (by simp [h1])⟩ hLR
    · exact absurd ⟨hL (k := 0) hab hsub (by simp [h1]), hR hab' hsub' h2⟩ hLR
    · have h3 := max_lt hab (show a' - m < b a by linarith)
      have h4 := le_max_left a (a' - m)
      have h5 := le_max_right a (a' - m)
      exact hzero (huniq ha' ha.2.1 hbU hsub (y := (max a (a' - m) + b a) / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1

end FurtherNotions.RelativeHandlebody

end
