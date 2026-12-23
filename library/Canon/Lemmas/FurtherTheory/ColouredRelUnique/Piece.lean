/-
A family of bands along one piece between two gates.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Reading

/-!
# One piece of a band

Between two consecutive gates a piece runs in an open cell, which is the domain of coordinates `ψ`
with values in all of `ℂ`.  Given families of bands near the two gates, the cores are continued by
linear interpolation in `ψ`, and close enough to the gates no core returns to its end; then the
band is continued by `FurtherTheory.ColouredRelUnique.exists_middle`.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_core`, `FurtherTheory.ColouredRelUnique.exists_piece`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {ψ : OpenPartialHomeomorph F ℂ} {t₀ t₁ δ : ℝ}

/-- Points which stay away from a compact set near a time at which they are off it. -/
theorem exists_pos_notMem {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) {g : ℝ × ℝ → X} {p q t : ℝ}
    (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc p q))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, t ∈ Icc p q → g (u, t) ∉ K) :
    ∃ η > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc p q, |s - t| ≤ η → g (u, s) ∉ K := by
  obtain ⟨O, hO, hgO⟩ := (continuousOn_iff'.1 hg) Kᶜ hK.isClosed.isOpen_compl
  obtain ⟨η, hη, hη'⟩ := exists_pos_forall_mem ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := p) (b := q))) hO (g := fun x : ℝ × ℝ => |x.2 - t|) (by fun_prop)
    (fun _ _ => abs_nonneg _) fun x hx hx0 => by
      have hxt : x.2 = t := sub_eq_zero.1 (abs_eq_zero.1 hx0)
      have hmem : x ∈ g ⁻¹' Kᶜ ∩ Icc 0 1 ×ˢ Icc p q := ⟨by
        show g (x.1, x.2) ∉ K
        rw [hxt]
        exact h x.1 hx.1 (hxt ▸ hx.2), hx⟩
      exact (hgO ▸ hmem : x ∈ O ∩ Icc 0 1 ×ˢ Icc p q).1
  exact ⟨η, hη, fun u hu s hs hst => (hgO.symm ▸
    (⟨hη' (u, s) ⟨hu, hs⟩ hst, hu, hs⟩ : (u, s) ∈ O ∩ Icc 0 1 ×ˢ Icc p q) :
      (u, s) ∈ g ⁻¹' Kᶜ ∩ Icc 0 1 ×ˢ Icc p q).1⟩

/-- **The cores along a piece.** -/
theorem exists_core (hψt : ψ.target = univ) (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hδ : 0 < δ) (hδt : 2 * δ < t₁ - t₀) {g : ℝ × ℝ → F} {b : ℝ → ℝ → F} {p₀ p₁ : F}
    (hgl : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (Icc 0 1 ×ˢ Icc t₀ (t₀ + δ)))
    (hgr : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (Icc 0 1 ×ˢ Icc (t₁ - δ) t₁))
    (hb : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (b j) (Icc t₀ t₁))
    (hgb : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc t₀ (t₀ + δ) ∪ Icc (t₁ - δ) t₁, g (j, s) = b j s)
    (hg0 : ∀ u ∈ Icc (0 : ℝ) 1, g (u, t₀) = p₀) (hg1 : ∀ u ∈ Icc (0 : ℝ) 1, g (u, t₁) = p₁)
    (hp₀ : p₀ ∉ ψ.source) (hp₁ : p₁ ∉ ψ.source) (hp : p₀ ≠ p₁)
    (hgml : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc t₀ (t₀ + δ), g (u, s) ∈ ψ.source)
    (hgmr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (t₁ - δ) t₁, g (u, s) ∈ ψ.source)
    (hbm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioo t₀ t₁, b j s ∈ ψ.source)
    (hgil : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => g (u, s)) (Icc t₀ (t₀ + δ)))
    (hgir : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => g (u, s)) (Icc (t₁ - δ) t₁)) :
    ∃ (c : ℝ × ℝ → ℂ) (η₀ : ℝ), 0 < η₀ ∧ η₀ ≤ δ / 4 ∧
      ContDiffOn ℝ ∞ c (Icc 0 1 ×ˢ Ioo t₀ t₁) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc t₀ (t₀ + δ / 2) ∪ Ico (t₁ - δ / 2) t₁,
        c (u, s) = ψ (g (u, s))) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioo t₀ t₁, c (j, s) = ψ (b j s)) ∧
      ∀ η ∈ Ioc 0 η₀, ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Ioc (t₀ + η) (t₁ - η), c (u, s) ≠ c (u, t₀ + η)) ∧
          ∀ s ∈ Ico (t₀ + η) (t₁ - η), c (u, s) ≠ c (u, t₁ - η) := by
  let I : Set ℝ := Icc 0 1
  let Z : Set ℝ := Icc t₀ (t₀ + δ) ∪ Icc (t₁ - δ) t₁
  let J : Set ℝ := Ioo t₀ t₁
  have hZm : ∀ u ∈ I, ∀ s ∈ J ∩ Z, g (u, s) ∈ ψ.source := by
    rintro u hu s ⟨hs, h | h⟩
    · exact hgml u hu s ⟨hs.1, h.2⟩
    · exact hgmr u hu s ⟨h.1, hs.2⟩
  let χ : ℝ → ℝ := fun s => Real.smoothTransition ((s - (t₀ + δ / 2)) / (δ / 4)) *
    Real.smoothTransition ((t₁ - δ / 2 - s) / (δ / 4))
  have hδ4 : 0 < δ / 4 := by linarith
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ0 : ∀ s, s ≤ t₀ + δ / 2 ∨ t₁ - δ / 2 ≤ s → χ s = 0 := by
    rintro s (h | h)
    · simp [χ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hδ4.le)]
    · simp [χ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hδ4.le)]
  have hχ1 : ∀ s, t₀ + 3 * δ / 4 ≤ s → s ≤ t₁ - 3 * δ / 4 → χ s = 1 := fun s h h' => by
    simp [χ, Real.smoothTransition.one_of_one_le
      ((one_le_div hδ4).2 (by linarith : δ / 4 ≤ s - (t₀ + δ / 2))),
      Real.smoothTransition.one_of_one_le
      ((one_le_div hδ4).2 (by linarith : δ / 4 ≤ t₁ - δ / 2 - s))]
  let c : ℝ × ℝ → ℂ := fun p => (1 - χ p.2) • ψ (g p) +
    χ p.2 • ((1 - p.1) • ψ (b 0 p.2) + p.1 • ψ (b 1 p.2))
  have hj : ∀ j ∈ ({0, 1} : Set ℝ), j ∈ I := by rintro j (rfl | rfl) <;> simp [I]
  have hcb : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ J, c (j, s) = ψ (b j s) := by
    intro j hj' s hs
    rcases eq_or_ne (χ s) 1 with h | h
    · rcases hj' with rfl | rfl <;> simp [c, h]
    · have hsZ : s ∈ Z := by
        by_contra hn
        simp only [Z, mem_union, mem_Icc, not_or, not_and_or, not_le] at hn
        exact h (hχ1 s (by rcases hn.1 with h' | h' <;> linarith [hs.1])
          (by rcases hn.2 with h' | h' <;> linarith [hs.2]))
      have := hgb j hj' s hsZ
      rcases hj' with rfl | rfl <;> simp [c, this] <;> ring
  have hcg : ∀ u ∈ I, ∀ s ∈ Ioc t₀ (t₀ + δ / 2) ∪ Ico (t₁ - δ / 2) t₁,
      c (u, s) = ψ (g (u, s)) := fun u _ s hs => by
    simp [c, hχ0 s (hs.imp (fun h => h.2) fun h => h.1)]
  have hc : ContDiffOn ℝ ∞ c (I ×ˢ J) := by
    have hgood : ∀ (lo hi : ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (I ×ˢ Icc lo hi) →
        Icc lo hi ⊆ Z → ContDiffOn ℝ ∞ (fun p => ψ (g p)) (I ×ˢ (J ∩ Icc lo hi)) :=
      fun lo hi h hsub => contMDiffOn_iff_contDiffOn.1
        (hψ.comp (h.mono (prod_mono_right inter_subset_right))
          fun p hp => hZm p.1 hp.1 p.2 ⟨hp.2.1, hsub hp.2.2⟩)
    refine (contDiffOn_cutoff (f := fun p : ℝ × ℝ => ψ (g p)) (χ := fun p : ℝ × ℝ => χ p.2)
      (A := I ×ˢ Z) (hχ.comp contDiff_snd).contDiffOn ?_ ?_).add
      ((hχ.comp contDiff_snd).contDiffOn.smul (contDiffOn_interp contDiff_fst ?_ ?_))
    · rintro p ⟨hp, hp'⟩
      rcases lt_or_ge p.2 (t₁ - δ) with h | h
      · have hl : p.2 ∈ Icc t₀ (t₀ + δ) := hp'.2.resolve_right fun h' => h.not_ge h'.1
        refine ((hgood t₀ (t₀ + δ) hgl subset_union_left) p ⟨hp.1, hp.2, hl⟩).mono_of_mem_nhdsWithin ?_
        refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds h))) ?_
        exact fun y hy => ⟨hy.1.1.1, hy.1.1.2, hy.1.2.2.resolve_right fun h' =>
          (not_le.2 (hy.2 : y.2 < t₁ - δ)) h'.1⟩
      · have hr : p.2 ∈ Icc (t₁ - δ) t₁ := ⟨h, hp.2.2.le⟩
        refine ((hgood (t₁ - δ) t₁ hgr subset_union_right) p ⟨hp.1, hp.2, hr⟩).mono_of_mem_nhdsWithin ?_
        refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_snd).mem_nhds
            (by linarith : t₀ + δ < p.2)))) ?_
        exact fun y hy => ⟨hy.1.1.1, hy.1.1.2, hy.1.2.2.resolve_left fun h' =>
          (not_le.2 (hy.2 : t₀ + δ < y.2)) h'.2⟩
    · intro p hp
      rcases lt_or_ge p.2 (t₀ + δ) with h | h
      · refine .inl (mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds h))) ?_)
        exact fun y hy => ⟨hy.1.1, .inl ⟨hy.1.2.1.le, le_of_lt (hy.2 : y.2 < t₀ + δ)⟩⟩
      rcases lt_or_ge (t₁ - δ) p.2 with h' | h'
      · refine .inl (mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_snd).mem_nhds h'))) ?_)
        exact fun y hy => ⟨hy.1.1, .inr ⟨le_of_lt (hy.2 : t₁ - δ < y.2), hy.1.2.2.le⟩⟩
      · refine .inr (eventually_nhdsWithin_of_eventually_nhds
          (mem_of_superset (((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)).mem_nhds
            (⟨show t₀ + 3 * δ / 4 < p.2 by linarith, show p.2 < t₁ - 3 * δ / 4 by linarith⟩ :
              p ∈ {y : ℝ × ℝ | t₀ + 3 * δ / 4 < y.2} ∩ {y : ℝ × ℝ | y.2 < t₁ - 3 * δ / 4})) fun y hy => hχ1 y.2 hy.1.le hy.2.le))
    · exact (contMDiffOn_iff_contDiffOn.1 (hψ.comp ((hb 0 (by simp)).mono Ioo_subset_Icc_self)
        fun s hs => hbm 0 (by simp) s hs)).comp contDiff_snd.contDiffOn fun p hp => hp.2
    · exact (contMDiffOn_iff_contDiffOn.1 (hψ.comp ((hb 1 (by simp)).mono Ioo_subset_Icc_self)
        fun s hs => hbm 1 (by simp) s hs)).comp contDiff_snd.contDiffOn fun p hp => hp.2
  -- the points of the cores away from one end
  let Mid : Set F := (ψ.symm ∘ c) '' (I ×ˢ Icc (t₀ + δ / 2) (t₁ - δ / 2))
  have hMidsub : Mid ⊆ ψ.source := by
    rintro _ ⟨p, -, rfl⟩
    exact ψ.map_target (hψt ▸ mem_univ _)
  have hMid : IsCompact Mid := by
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    exact ψ.continuousOn_symm.comp (hc.continuousOn.mono (prod_mono_right fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)) fun p _ => hψt ▸ mem_univ _
  have hgc : ∀ lo hi, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (I ×ˢ Icc lo hi) →
      ContinuousOn g (I ×ˢ Icc lo hi) := fun lo hi h => h.continuousOn
  let K₁ : Set F := Mid ∪ g '' (I ×ˢ Icc (t₁ - δ) t₁)
  let K₀ : Set F := Mid ∪ g '' (I ×ˢ Icc t₀ (t₀ + δ))
  obtain ⟨ηl, hηl, hl⟩ := exists_pos_notMem (K := K₁)
    (hMid.union ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hgc _ _ hgr)))
    (hgc _ _ hgl) (t := t₀) fun u hu _ => by
      rw [hg0 u hu]
      rintro (h | ⟨⟨u', s⟩, ⟨hu', hs⟩, he⟩)
      · exact hp₀ (hMidsub h)
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hp ((he.symm.trans (hg1 u' hu')) : p₀ = p₁)
        · exact hp₀ (he ▸ hgmr u' hu' s ⟨hs.1, hlt⟩)
  obtain ⟨ηr, hηr, hr⟩ := exists_pos_notMem (K := K₀)
    (hMid.union ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hgc _ _ hgl)))
    (hgc _ _ hgr) (t := t₁) fun u hu _ => by
      rw [hg1 u hu]
      rintro (h | ⟨⟨u', s⟩, ⟨hu', hs⟩, he⟩)
      · exact hp₁ (hMidsub h)
      · rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · exact hp ((hg0 u' hu').symm.trans he)
        · exact hp₁ (he ▸ hgml u' hu' s ⟨hlt, hs.2⟩)
  refine ⟨c, min (δ / 4) (min ηl ηr), lt_min hδ4 (lt_min hηl hηr), min_le_left _ _, hc, hcg, hcb,
    fun η hη u hu => ?_⟩
  have h4 : η ≤ δ / 4 := hη.2.trans (min_le_left _ _)
  have hel : η ≤ ηl := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have her : η ≤ ηr := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hne : ∀ s s', s ∈ J → s' ∈ J → g (u, s) ≠ ψ.symm (c (u, s')) →
      g (u, s) ∈ ψ.source → c (u, s) = ψ (g (u, s)) → c (u, s') ≠ c (u, s) := by
    intro s s' _ _ hd hm he h
    rw [h, he, ψ.left_inv hm] at hd
    exact hd rfl
  have hcmid : ∀ s ∈ Icc (t₀ + δ / 2) (t₁ - δ / 2), ψ.symm (c (u, s)) ∈ Mid :=
    fun s hs => ⟨(u, s), ⟨hu, hs⟩, rfl⟩
  have hcl : ∀ s ∈ Ioc t₀ (t₀ + δ / 2), ψ.symm (c (u, s)) = g (u, s) := fun s hs => by
    rw [hcg u hu s (.inl hs), ψ.left_inv (hgml u hu s ⟨hs.1, by linarith [hs.2]⟩)]
  have hcr : ∀ s ∈ Ico (t₁ - δ / 2) t₁, ψ.symm (c (u, s)) = g (u, s) := fun s hs => by
    rw [hcg u hu s (.inr hs), ψ.left_inv (hgmr u hu s ⟨by linarith [hs.1], hs.2⟩)]
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have ha : t₀ + η ∈ Ioc t₀ (t₀ + δ / 2) := ⟨by linarith [hη.1], by linarith⟩
    refine hne (t₀ + η) s ⟨ha.1, by linarith⟩ ⟨by linarith [hs.1, hη.1], by linarith [hs.2, hη.1]⟩ ?_
      (hgml u hu _ ⟨ha.1, by linarith⟩) (hcg u hu _ (.inl ha))
    have hK := hl u hu (t₀ + η) ⟨ha.1.le, by linarith⟩ (by
      rw [add_sub_cancel_left, abs_of_pos hη.1]; exact hel)
    rcases le_or_gt s (t₀ + δ / 2) with h | h
    · rw [hcl s ⟨by linarith [hs.1, hη.1], h⟩]
      exact fun he => hs.1.ne (hgil u hu ⟨ha.1.le, by linarith⟩
        ⟨by linarith [hs.1, hη.1], by linarith⟩ he)
    rcases le_or_gt s (t₁ - δ / 2) with h' | h'
    · exact fun he => hK (.inl (he ▸ hcmid s ⟨h.le, h'⟩))
    · rw [hcr s ⟨h'.le, by linarith [hs.2, hη.1]⟩]
      exact fun he => hK (.inr ⟨(u, s), ⟨hu, by linarith, by linarith [hs.2, hη.1]⟩, he.symm⟩)
  · have ha : t₁ - η ∈ Ico (t₁ - δ / 2) t₁ := ⟨by linarith, by linarith [hη.1]⟩
    refine hne (t₁ - η) s ⟨by linarith, ha.2⟩ ⟨by linarith [hs.1, hη.1], by linarith [hs.2, hη.1]⟩ ?_
      (hgmr u hu _ ⟨by linarith, ha.2⟩) (hcg u hu _ (.inr ha))
    have hK := hr u hu (t₁ - η) ⟨by linarith, ha.2.le⟩ (by
      rw [abs_sub_comm, sub_sub_cancel, abs_of_pos hη.1]; exact her)
    rcases le_or_gt (t₁ - δ / 2) s with h | h
    · rw [hcr s ⟨h, by linarith [hs.2, hη.1]⟩]
      exact fun he => hs.2.ne' (hgir u hu ⟨by linarith, ha.2.le⟩
        ⟨by linarith, by linarith [hs.2, hη.1]⟩ he)
    rcases le_or_gt (t₀ + δ / 2) s with h' | h'
    · exact fun he => hK (.inl (he ▸ hcmid s ⟨h', h.le⟩))
    · rw [hcl s ⟨by linarith [hs.1, hη.1], h'.le⟩]
      exact fun he => hK (.inr ⟨(u, s), ⟨hu, by linarith [hs.1, hη.1], by linarith⟩, he.symm⟩)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] in
/-- A band thin enough along a compact interval of a cell stays in the cell. -/
theorem exists_pos_thin {f : ℝ × ℝ × ℝ → F} {p q : ℝ}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ (Icc p q ×ˢ Icc (-1) 1)))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc p q, f (u, s, 0) ∈ ψ.source) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc p q, ∀ r ∈ Icc (-1 : ℝ) 1, |r| ≤ ε →
      f (u, s, r) ∈ ψ.source := by
  obtain ⟨O, hO, hfO⟩ := (continuousOn_iff'.1 hf) ψ.source ψ.open_source
  let D : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc p q ×ˢ Icc (-1) 1)
  obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_mem
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := p) (b := q)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))) hO
    (g := fun x : ℝ × ℝ × ℝ => |x.2.2|) (by fun_prop) (fun _ _ => abs_nonneg _) fun x hx hx0 => by
      have hm : x ∈ f ⁻¹' ψ.source ∩ D := ⟨by
        have := h x.1 hx.1 x.2.1 hx.2.1
        rwa [← abs_eq_zero.1 hx0] at this, hx⟩
      exact (hfO ▸ hm : x ∈ O ∩ D).1
  exact ⟨ε, hε, fun u hu s hs r hr hrε => (hfO.symm ▸
    (⟨hε' (u, s, r) ⟨hu, hs, hr⟩ hrε, hu, hs, hr⟩ : (u, s, r) ∈ O ∩ D) :
      (u, s, r) ∈ f ⁻¹' ψ.source ∩ D).1⟩

omit [T2Space F] in
/-- **A family of bands along a piece**, with cores `c` read in the coordinates of the cell. -/
theorem exists_piece (hψt : ψ.target = univ) (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm univ) {a a₃ b₃ b' : ℝ} (ha : a < a₃)
    (hab : a₃ < b₃) (hb : b₃ < b') {Gl Gr : ℝ × ℝ × ℝ → F} {β : ℝ → ℝ × ℝ → F} {c : ℝ × ℝ → ℂ}
    (hGl : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ Gl (Icc 0 1 ×ˢ (Icc a a₃ ×ˢ Icc (-1) 1)))
    (hGr : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ Gr (Icc 0 1 ×ˢ (Icc b₃ b' ×ˢ Icc (-1) 1)))
    (hβ : ∀ j ∈ ({0, 1} : Set ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (β j) (Icc a b' ×ˢ Icc (-1) 1))
    (hGlβ : ∀ j ∈ ({0, 1} : Set ℝ), ∀ p ∈ Icc a a₃ ×ˢ Icc (-1 : ℝ) 1, Gl (j, p) = β j p)
    (hGrβ : ∀ j ∈ ({0, 1} : Set ℝ), ∀ p ∈ Icc b₃ b' ×ˢ Icc (-1 : ℝ) 1, Gr (j, p) = β j p)
    (hGlm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a a₃, Gl (u, s, 0) ∈ ψ.source)
    (hGrm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc b₃ b', Gr (u, s, 0) ∈ ψ.source)
    (hβm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b', β j (s, 0) ∈ ψ.source)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 1 ×ˢ Icc a b'))
    (hcl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a a₃, c (u, s) = ψ (Gl (u, s, 0)))
    (hcr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc b₃ b', c (u, s) = ψ (Gr (u, s, 0)))
    (hcβ : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b', c (j, s) = ψ (β j (s, 0)))
    (hi : ∀ j ∈ ({0, 1} : Set ℝ), InjOn (fun s => β j (s, 0)) (Icc a b'))
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc a b', c (u, s) ≠ c (u, a))
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico a b', c (u, s) ≠ c (u, b'))
    (hGli : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a a₃, Function.Injective (mfderivWithin
      𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => Gl (u, p)) (Icc a a₃ ×ˢ Icc (-1) 1) (s, 0)))
    (hGri : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc b₃ b', Function.Injective (mfderivWithin
      𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => Gr (u, p)) (Icc b₃ b' ×ˢ Icc (-1) 1) (s, 0)))
    (hβi : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b', Function.Injective (mfderivWithin
      𝓘(ℝ, ℝ × ℝ) (𝓡 2) (β j) (Icc a b' ×ˢ Icc (-1) 1) (s, 0))) :
    ∃ (K a₁ b₁ : ℝ), 0 < K ∧ a < a₁ ∧ a₁ < a₃ ∧ b₃ < b₁ ∧ b₁ < b' ∧
      ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ → (∀ s ∈ Icc a b', K ≤ κ s) → ∃ H : ℝ × ℝ × ℝ → F,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ H (Icc 0 1 ×ˢ (Icc a b' ×ˢ Icc (-1) 1)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a a₁, ∀ t ∈ Icc (-1 : ℝ) 1,
          H (u, s, t) = Gl (u, s, squeeze (κ s) t)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc b₁ b', ∀ t ∈ Icc (-1 : ℝ) 1,
          H (u, s, t) = Gr (u, s, squeeze (κ s) t)) ∧
        (∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b', ∀ t ∈ Icc (-1 : ℝ) 1,
          H (j, s, t) = β j (s, squeeze (κ s) t)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b', H (u, s, 0) ∈ ψ.source ∧
          derivWithin (fun t => ψ (H (u, s, t))) (Icc (-1) 1) 0 ≠ 0 := by
  let I : Set ℝ := Icc 0 1
  let T : Set ℝ := Icc (-1) 1
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hsl : Icc a a₃ ⊆ Icc a b' := Icc_subset_Icc_right (hab.trans hb).le
  have hsr : Icc b₃ b' ⊆ Icc a b' := Icc_subset_Icc_left (ha.trans hab).le
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have m1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  obtain ⟨εl, hεl, hεl'⟩ := exists_pos_thin hGl.continuousOn hGlm
  obtain ⟨εr, hεr, hεr'⟩ := exists_pos_thin hGr.continuousOn hGrm
  obtain ⟨ε0, hε0, hε0'⟩ := exists_pos_thin (f := fun x : ℝ × ℝ × ℝ => β 0 x.2)
    ((hβ 0 m0).continuousOn.comp continuous_snd.continuousOn fun x hx => hx.2)
    fun u _ s hs => hβm 0 m0 s hs
  obtain ⟨ε1, hε1, hε1'⟩ := exists_pos_thin (f := fun x : ℝ × ℝ × ℝ => β 1 x.2)
    ((hβ 1 m1).continuousOn.comp continuous_snd.continuousOn fun x hx => hx.2)
    fun u _ s hs => hβm 1 m1 s hs
  set ε := min (min εl εr) (min ε0 ε1)
  have hε : 0 < ε := lt_min (lt_min hεl hεr) (lt_min hε0 hε1)
  refine ⟨ε⁻¹, (a + a₃) / 2, (b' + b₃) / 2, inv_pos.2 hε, by linarith, by linarith, by linarith,
    by linarith, fun κ hκ hK => ?_⟩
  have hsq : ∀ s ∈ Icc a b', ∀ t : ℝ, |squeeze (κ s) t| ≤ ε := fun s hs t => by
    have hk : 0 < κ s := (inv_pos.2 hε).trans_le (hK s hs)
    exact (abs_squeeze_le_inv hk t).trans (inv_le_of_inv_le₀ hε (hK s hs))
  have hεle : ε ≤ εl ∧ ε ≤ εr ∧ ε ≤ ε0 ∧ ε ≤ ε1 := by simp [ε]
  let mid : ℝ := (a₃ + b₃) / 2
  let sq : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, x.2.1, squeeze (κ x.2.1) x.2.2)
  have hsqc : ContDiff ℝ ∞ sq := contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_squeeze.comp ((hκ.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))))
  let G : ℝ × ℝ × ℝ → ℂ := fun x =>
    if x.2.1 ≤ mid then ψ (Gl (sq x)) else ψ (Gr (sq x))
  let e : ℝ → ℝ × ℝ → ℂ := fun j p => ψ (β j (p.1, squeeze (κ p.1) p.2))
  have hGl' : ∀ u s t, s ∈ Icc a a₃ → G (u, s, t) = ψ (Gl (u, s, squeeze (κ s) t)) :=
    fun u s t hs => if_pos (by simp only [mid]; linarith [hs.2] : s ≤ mid)
  have hGr' : ∀ u s t, s ∈ Icc b₃ b' → G (u, s, t) = ψ (Gr (u, s, squeeze (κ s) t)) :=
    fun u s t hs => if_neg (by simp only [mid, not_le]; linarith [hs.1] : ¬ s ≤ mid)
  have hleft : ContDiffOn ℝ ∞ (fun x => ψ (Gl (sq x))) (I ×ˢ (Icc a a₃ ×ˢ T)) :=
    contMDiffOn_iff_contDiffOn.1 (hψ.comp (hGl.comp hsqc.contMDiff.contMDiffOn
      fun x hx => ⟨hx.1, hx.2.1, squeeze_mem_Icc _ hx.2.2⟩) fun x hx =>
      hεl' _ hx.1 _ hx.2.1 _ (squeeze_mem_Icc _ hx.2.2) ((hsq _ (hsl hx.2.1) _).trans hεle.1))
  have hright : ContDiffOn ℝ ∞ (fun x => ψ (Gr (sq x))) (I ×ˢ (Icc b₃ b' ×ˢ T)) :=
    contMDiffOn_iff_contDiffOn.1 (hψ.comp (hGr.comp hsqc.contMDiff.contMDiffOn
      fun x hx => ⟨hx.1, hx.2.1, squeeze_mem_Icc _ hx.2.2⟩) fun x hx =>
      hεr' _ hx.1 _ hx.2.1 _ (squeeze_mem_Icc _ hx.2.2) ((hsq _ (hsr hx.2.1) _).trans hεle.2.1))
  have hG : ContDiffOn ℝ ∞ G (I ×ˢ ((Icc a a₃ ∪ Icc b₃ b') ×ˢ T)) := by
    rintro x ⟨hu, hs | hs, ht⟩
    · refine ((hleft x ⟨hu, hs, ht⟩).congr (fun y hy => hGl' y.1 y.2.1 y.2.2 hy.2.1)
        (hGl' _ _ _ hs)).mono_of_mem_nhdsWithin ?_
      refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds
          (lt_of_le_of_lt hs.2 hab : x.2.1 < b₃)))) ?_
      exact fun y hy => ⟨hy.1.1, hy.1.2.1.resolve_right fun h' =>
        (not_le.2 (hy.2 : y.2.1 < b₃)) h'.1, hy.1.2.2⟩
    · refine ((hright x ⟨hu, hs, ht⟩).congr (fun y hy => hGr' y.1 y.2.1 y.2.2 hy.2.1)
        (hGr' _ _ _ hs)).mono_of_mem_nhdsWithin ?_
      refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds
          (lt_of_lt_of_le hab hs.1 : a₃ < x.2.1)))) ?_
      exact fun y hy => ⟨hy.1.1, hy.1.2.1.resolve_left fun h' =>
        (not_le.2 (hy.2 : a₃ < y.2.1)) h'.2, hy.1.2.2⟩
  have hsqp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, squeeze (κ p.1) p.2) :=
    contDiff_fst.prodMk (contDiff_squeeze.comp ((hκ.comp contDiff_fst).prodMk contDiff_snd))
  have heps : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc a b', ∀ t ∈ T,
      β j (s, squeeze (κ s) t) ∈ ψ.source := by
    rintro j (rfl | rfl) s hs t ht
    · exact hε0' 0 ⟨le_rfl, zero_le_one⟩ s hs _ (squeeze_mem_Icc _ ht)
        ((hsq s hs t).trans hεle.2.2.1)
    · exact hε1' 0 ⟨le_rfl, zero_le_one⟩ s hs _ (squeeze_mem_Icc _ ht)
        ((hsq s hs t).trans hεle.2.2.2)
  have he : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (e j) (Icc a b' ×ˢ T) := fun j hj =>
    contMDiffOn_iff_contDiffOn.1 (hψ.comp ((hβ j hj).comp hsqp.contMDiff.contMDiffOn
      fun p hp => ⟨hp.1, squeeze_mem_Icc _ hp.2⟩) fun p hp => heps j hj _ hp.1 _ hp.2)
  -- the derivatives do not see the squeeze
  have hder : ∀ (c₀ : ℝ → ℂ) (f : ℝ × ℝ → F) (lo hi : ℝ), lo < hi → Icc lo hi ⊆ Icc a b' →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (Icc lo hi ×ˢ T) →
      ∀ s ∈ Icc lo hi, f (s, 0) ∈ ψ.source →
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (Icc lo hi ×ˢ T) (s, 0)) →
      (∀ r ∈ Icc lo hi, c₀ r = ψ (f (r, 0))) → DifferentiableWithinAt ℝ c₀ (Icc a b') s →
        (derivWithin (fun t => ψ (f (s, squeeze (κ s) t))) T 0 /
          derivWithin c₀ (Icc a b') s).im ≠ 0 := by
    intro c₀ f lo hi hlh hsub hf s hs hm hinj hcf hcd
    have hu := uniqueDiffOn_Icc hlh
    have hfd := (hf (s, 0) ⟨hs, h0T⟩).mdifferentiableWithinAt (by simp)
    have h := (injective_reading_iff hψ (hψt ▸ hψ') hfd hs h0T (hu s hs) (hT 0 h0T) hm).1 hinj
    rw [derivWithin_congr (fun r hr => (hcf r hr).symm) (hcf s hs).symm,
      derivWithin_eq_of_subset hsub hcd (hu s hs)] at h
    rwa [derivWithin_comp_squeeze (g := fun r => ψ (f (s, r))) (κ s)]
    exact mdifferentiableWithinAt_iff_differentiableWithinAt.1
      (((hψ.contMDiffAt (ψ.open_source.mem_nhds hm)).mdifferentiableAt (by simp)
        ).comp_mdifferentiableWithinAt (0 : ℝ) (hfd.comp (0 : ℝ) (f := fun r : ℝ => (s, r))
          ((by fun_prop : ContDiff ℝ ∞ fun r : ℝ => (s, r)).contMDiff.mdifferentiable (by simp)
            0).mdifferentiableWithinAt fun r hr => ⟨hs, hr⟩))
  have hcd : ∀ u ∈ I, ∀ s ∈ Icc a b',
      DifferentiableWithinAt ℝ (fun r => c (u, r)) (Icc a b') s := fun u hu s hs =>
    ((hc.comp (f := fun r : ℝ => (u, r)) (by fun_prop) fun r hr => ⟨hu, hr⟩).differentiableOn
      (by simp)) s hs
  have hjI : ∀ j ∈ ({0, 1} : Set ℝ), j ∈ I := by rintro j (rfl | rfl) <;> simp [I]
  have hsl' : ∀ u : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, p) := fun u => contDiff_prodMk_right u
  obtain ⟨H, hH, hHG, hHe, -, hHd⟩ :=
    exists_middle ha hab hb hc hG he
      (fun j hj s hs => by simp [e, hcβ j hj s hs])
      (fun u hu s hs => hs.elim (fun h => by rw [hGl' u s 0 h, squeeze_zero_right, hcl u hu s h])
        fun h => by rw [hGr' u s 0 h, squeeze_zero_right, hcr u hu s h])
      (fun j hj s hs t ht => hs.elim
        (fun h => by rw [hGl' j s t h, hGlβ j hj _ ⟨h, squeeze_mem_Icc _ ht⟩])
        fun h => by rw [hGr' j s t h, hGrβ j hj _ ⟨h, squeeze_mem_Icc _ ht⟩])
      (fun j hj x hx y hy hxy => hi j hj hx hy (ψ.injOn (hβm j hj x hx) (hβm j hj y hy)
        (((hcβ j hj x hx).symm.trans hxy).trans (hcβ j hj y hy))))
      hl hr
      (fun u hu s hs => by
        rcases hs with h | h
        · rw [derivWithin_congr (fun t _ => hGl' u s t h) (hGl' u s 0 h)]
          exact hder (fun r => c (u, r)) (fun p => Gl (u, p)) a a₃ ha hsl
            (hGl.comp (hsl' u).contMDiff.contMDiffOn fun p hp => ⟨hu, hp⟩) s h (hGlm u hu s h)
            (hGli u hu s h) (fun r hr => hcl u hu r hr) (hcd u hu s (hsl h))
        · rw [derivWithin_congr (fun t _ => hGr' u s t h) (hGr' u s 0 h)]
          exact hder (fun r => c (u, r)) (fun p => Gr (u, p)) b₃ b' hb hsr
            (hGr.comp (hsl' u).contMDiff.contMDiffOn fun p hp => ⟨hu, hp⟩) s h (hGrm u hu s h)
            (hGri u hu s h) (fun r hr => hcr u hu r hr) (hcd u hu s (hsr h)))
      (fun j hj s hs => hder (fun r => c (j, r)) (β j) a b' (ha.trans (hab.trans hb))
        subset_rfl (hβ j hj) s hs (hβm j hj s hs) (hβi j hj s hs) (fun r hr => hcβ j hj r hr)
        (hcd j (hjI j hj) s hs))
  -- back in the surface, cut off where the family agrees with the zones
  refine ⟨fun x => ψ.symm (H x), ?_, fun u hu s hs t ht => ?_, fun u hu s hs t ht => ?_,
    fun j hj s hs t ht => ?_, fun u hu s hs => ⟨ψ.map_target (hψt ▸ mem_univ _), ?_⟩⟩
  · exact hψ'.comp hH.contMDiffOn fun x _ => mem_univ _
  · have hsZ : s ∈ Icc a a₃ := ⟨hs.1, by linarith [hs.2]⟩
    show ψ.symm (H (u, s, t)) = _
    rw [hHG u hu s (.inl ⟨hs.1, by linarith [hs.2]⟩) t ht, hGl' u s t hsZ, ψ.left_inv
      (hεl' u hu s hsZ _ (squeeze_mem_Icc _ ht) ((hsq s (hsl hsZ) t).trans hεle.1))]
  · have hsZ : s ∈ Icc b₃ b' := ⟨by linarith [hs.1], hs.2⟩
    show ψ.symm (H (u, s, t)) = _
    rw [hHG u hu s (.inr ⟨by linarith [hs.1], hs.2⟩) t ht, hGr' u s t hsZ, ψ.left_inv
      (hεr' u hu s hsZ _ (squeeze_mem_Icc _ ht) ((hsq s (hsr hsZ) t).trans hεle.2.1))]
  · show ψ.symm (H (j, s, t)) = _
    rw [hHe j hj s hs t ht]
    exact ψ.left_inv (heps j hj s hs t ht)
  · rw [derivWithin_congr (fun t _ => ψ.right_inv (hψt ▸ mem_univ _))
      (ψ.right_inv (hψt ▸ mem_univ _))]
    exact hHd u hu s hs

end FurtherTheory.ColouredRelUnique
