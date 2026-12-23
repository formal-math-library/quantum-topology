/-
Ribbons about loops in one page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageComponents
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Ribbon
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RibbonPaths

/-!
# Ribbons in one page

The points of a page where a function about loops is small form a ribbon.

## Main results

* `FurtherProofs.ContactClass.IsRibbonFunction.exists_forall_isRibbon`: the ribbons.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- **Ribbons in one page.**  The loops `g i` cross the strips `F (j i)` once each and no others,
and cut no part of the page off from the binding.  Then the points where a function about the loops
is small form a ribbon, and the components of the page without the closed ribbon of double width
come to the binding and to that ribbon. -/
theorem IsRibbonFunction.exists_forall_isRibbon [CompactSpace M]
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π) (hP : IsPreconnected (openPage L π))
    {T : Knot.Tube L} {δ : ℝ} {ι κ : Type} [Finite ι] [Nonempty κ] {F : ι → ℝ × ℝ → M}
    (hF : IsStripSystem π T δ F) {j : κ → ι} (hj : Injective j) {g : κ → ℝ → M} {w : M}
    (hg : ∀ i, Continuous (g i)) (hg0 : ∀ i, g i 0 = w) (hg1 : ∀ i, g i 1 = w)
    (hgi : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g i u = g k v → i = k ∧ u = v)
    (hgP : (⋃ i, g i '' Icc 0 1) ⊆ openPage L π) {V : Set M} {ε ρ r : ℝ} {f : M → ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < 1 / 2)
    (h : IsRibbonFunction π (openPage L π) (fun k => F (j k)) (⋃ i, g i '' Icc 0 1) V ε ρ f)
    (hgF : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g i u = F k p → k = j i ∧ p.1 = 1 / 2)
    (hc : ∀ i, ∀ s ∈ Icc (-r) r, ∃ u ∈ Ioo (0 : ℝ) 1, g i u = F (j i) (1 / 2, s))
    (hreach : ∀ x, π x = -1 → x ∉ ⋃ i, range (L i) → x ∉ ⋃ i, g i '' Icc 0 1 →
      ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ i, range (L i)).Nonempty ∧
        C ⊆ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \ ⋃ i, g i '' Icc 0 1) :
    ∃ τ₀ > 0, ∀ τ > 0, 2 * τ < τ₀ → ∀ A, A = {x ∈ V ∩ openPage L π | f x ≤ 2 * τ} →
      IsRibbon L π F j r τ {x ∈ V ∩ openPage L π | f x < τ} ∧ IsClosed A ∧
      ∀ x ∈ openPage L π \ A,
        (closure (connectedComponentIn (openPage L π \ A) x) ∩ ⋃ i, range (L i)).Nonempty ∧
        (closure (connectedComponentIn (openPage L π \ A) x) ∩ A).Nonempty := by
  set P := openPage L π with hPdef
  set B := ⋃ i, range (L i) with hBdef
  set Γ := ⋃ i, g i '' Icc 0 1 with hΓdef
  set Y := B ∪ {q | π q = -1} with hYdef
  have hBc : IsClosed B := L.isClosed_carrier
  have hY : IsClosed Y := by
    have h2 := ContinuousOn.isOpen_inter_preimage (f := π) (s := Bᶜ)
      (fun x hx => (hB.1 x hx).1.continuousAt.continuousWithinAt) hBc.isOpen_compl
      (isOpen_compl_singleton (x := -1))
    rw [← isOpen_compl_iff]
    convert h2 using 1
    ext x
    simp [hYdef]
  have hPY : P ⊆ Y := fun x hx => .inr hx.1
  have hYP : ∀ x ∈ Y, x ∉ B → x ∈ P := fun x hx hxB => ⟨hx.resolve_left hxB, hxB⟩
  let K : ℝ → Set M := fun t => {x ∈ V ∩ P | f x ≤ t}
  have hK : Monotone K := fun s t hst x hx => ⟨hx.1, hx.2.trans hst⟩
  have hKc : ∀ t ≤ ε, IsClosed (K t) := fun t ht => by
    have h1 := (h.continuousOn.mono fun x hx => hx.1.1).preimage_isClosed_of_isClosed
      h.isCompact.isClosed (isClosed_Iic (a := t))
    convert h1 using 1
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, hx.2.trans ht⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  have hpos : ∀ x ∈ V ∩ P, x ∉ Γ → 0 < f x := fun x hx hxΓ =>
    (h.nonneg x hx.1).lt_of_ne fun h0 => hxΓ ((h.eq_zero_iff x hx).1 h0.symm)
  have hzero : ∀ x ∈ Γ, x ∈ V ∩ P ∧ f x = 0 := fun x hx =>
    ⟨⟨h.subset hx, hgP hx⟩, (h.eq_zero_iff x ⟨h.subset hx, hgP hx⟩).2 hx⟩
  -- the points far from the loops
  obtain ⟨t₀, ht₀, hW⟩ := exists_forall_isPreconnected (Y := Y) (B := B) (Γ := Γ)
    (W := Y \ {x ∈ V | f x < ε}) hK (fun z hz => by
      by_cases hzK : z ∈ K ε
      · have h0 := hpos z hzK.1 hz.2
        exact ⟨f z / 2, by linarith, fun h' => by linarith [h'.2], hKc _ (by linarith [hzK.2])⟩
      · exact ⟨ε, hε, hzK, hKc ε le_rfl⟩)
    (fun z hz N hN => exists_isPreconnected_closedPage hB hz hN)
    (hY.sdiff (h.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Iio)).isCompact (by
      rintro x ⟨hxY, hx⟩
      have hxΓ : x ∉ Γ := fun h' => hx ⟨h.subset h', (hzero x h').2.trans_lt hε⟩
      by_cases hxB : x ∈ B
      · exact ⟨{x}, singleton_subset_iff.2 ⟨hxY, hxΓ⟩, isPreconnected_singleton, rfl, x, rfl, hxB⟩
      · obtain ⟨C, hC, hxC, hCB, hCY⟩ := hreach x (hYP x hxY hxB).1 hxB hxΓ
        exact ⟨C, hCY, hC, hxC, hCB⟩)
  -- the strips far from the middle
  obtain ⟨t₁, ht₁, hS⟩ : ∃ t₁ > 0, ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      (i ∈ range j → r / 8 ≤ |p.1 - 1 / 2|) → ∀ t < t₁, F i p ∉ K t := by
    let S : Set M := ⋃ i, F i '' {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) |
      i ∈ range j → r / 8 ≤ |p.1 - 1 / 2|}
    have hSc : IsCompact S := by
      refine isCompact_iUnion fun i => IsCompact.image_of_continuousOn ?_ ((hF.continuousOn i).mono
        fun p hp => ⟨hp.1.1, by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩)
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      by_cases hi : i ∈ range j
      · simp only [hi, true_imp_iff]
        exact isClosed_le continuous_const (by fun_prop)
      · simp only [hi, false_imp_iff]
        exact isClosed_univ
    obtain ⟨a, ha, haS⟩ := (hSc.inter_right (hKc ε le_rfl)).exists_forall_le' (f := f) (a := 0)
      (h.continuousOn.mono fun x hx => hx.2.1.1) (by
        rintro _ ⟨hx, hxK⟩
        refine hpos _ hxK.1 fun hxΓ => ?_
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨k, u, hu, he⟩ := mem_iUnion.1 hxΓ
        obtain ⟨rfl, hp1⟩ := hgF k i u hu p hp.1 he
        have := hp.2 (mem_range_self k)
        rw [hp1, sub_self, abs_zero] at this
        linarith)
    refine ⟨min a ε, lt_min ha hε, fun i p hp hpi t ht hK => ?_⟩
    have h1 := haS _ ⟨mem_iUnion.2 ⟨i, p, ⟨hp, hpi⟩, rfl⟩, hK.1,
      hK.2.trans (ht.le.trans (min_le_right a ε))⟩
    exact absurd (h1.trans hK.2) (not_le.2 (ht.trans_le (min_le_left a ε)))
  have := Finite.of_injective j hj
  refine ⟨min (min ε ρ) (min t₀ t₁), lt_min (lt_min hε (hr.trans hrρ)) (lt_min ht₀ ht₁),
    fun τ hτ hτ0 A hA => ?_⟩
  obtain ⟨⟨hτε, hτρ⟩, hτ0, hτ1⟩ := lt_min_iff.1 hτ0 |>.imp lt_min_iff.1 lt_min_iff.1
  -- no islands
  have hisl : ∀ t, 0 < t → t ≤ 2 * τ → ∀ x ∈ P, x ∉ K t →
      ∃ C ⊆ Y \ K t, IsPreconnected C ∧ x ∈ C ∧ (C ∩ B).Nonempty := by
    intro t ht htτ x hx hxK
    have hW' : ∀ y ∈ Y \ {x ∈ V | f x < ε},
        ∃ C ⊆ Y \ K t, IsPreconnected C ∧ y ∈ C ∧ (C ∩ B).Nonempty := fun y hy => by
      obtain ⟨C, hC, h1⟩ := hW y hy
      exact ⟨C, hC.trans (sdiff_subset_sdiff_right (hK (by linarith))), h1⟩
    by_cases hxV : x ∈ V ∧ f x < ε
    · have hfx : t < f x := not_le.1 fun h' => hxK ⟨⟨hxV.1, hx⟩, h'⟩
      obtain ⟨C, hCV, hC, hxC, hCx, y, hyC, hy⟩ :=
        h.exists_way_up hB ⟨hxV.1, hx⟩ (ht.trans hfx) hxV.2.le
      obtain ⟨D, hD, hDc, hyD, hDB⟩ := hW' y ⟨hPY (hCV hyC).2, fun h' => h'.2.ne hy⟩
      exact ⟨C ∪ D, union_subset (fun z hz => ⟨hPY (hCV hz).2, fun h' =>
        absurd (hfx.trans_le (hCx z hz)) (not_lt.2 h'.2)⟩) hD, hC.union y hyC hyD hDc, .inl hxC,
        hDB.mono (inter_subset_inter_left B subset_union_right)⟩
    · exact hW' x ⟨hPY hx, hxV⟩
  set Q := {x ∈ V ∩ P | f x < τ} with hQdef
  have hQK : closure Q ⊆ K τ :=
    closure_minimal (fun x hx => ⟨hx.1, hx.2.le⟩) (hKc τ (by linarith))
  have hsq : ∀ s ∈ Icc (-r) r, s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfar : ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2), r / 8 ≤ |p.1 - 1 / 2| →
      F (j k) p ∉ closure Q := fun k p hp hpr h' =>
    hS _ p hp (fun _ => hpr) τ (by linarith) (hQK h')
  have hle : ∀ p ∈ Icc (1 / 2 - r) (1 / 2 + r) ×ˢ Icc (-r) r,
      p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ := fun p hp =>
    prod_mono (Icc_subset_Icc (by linarith) (by linarith))
      (Icc_subset_Icc (by linarith) hrρ.le) hp
  refine ⟨⟨⟨V ∩ f ⁻¹' Iio τ, h.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Iio, ?_⟩,
    hQK.trans fun x hx => hx.1.2, fun k p hp => ?_, fun k p hp h' => ?_, hfar,
    fun i hi p hp h' => hS i p hp (fun h' => absurd h' hi) τ (by linarith) (hQK h'), ?_, ?_⟩,
    hA ▸ hKc _ hτε.le, ?_⟩
  · ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  · have h1 := h.apply_square k p (hle p hp)
    rw [← h1.2]
    exact ⟨fun hx => hx.2, fun hx => ⟨h1.1, hx⟩⟩
  · rw [← (h.apply_square k p (hle p hp)).2]
    exact (hQK h').2
  · intro s hs
    set R := ⋃ k, (fun t => F (j k) (t, s)) '' Icc (0 : ℝ) 1 with hR
    have hleg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g i u ∉ R →
        ∃ D ⊆ Q \ R, IsPreconnected D ∧ w ∈ D ∧ g i u ∈ D := by
      intro i u hu huR
      obtain ⟨u₀, hu₀, he⟩ := hc i s hs
      have key : ∀ v ∈ Icc (0 : ℝ) 1, v ≠ u₀ → g i v ∈ Q \ R := by
        intro v hv hne
        have h1 := hzero (g i v) (mem_iUnion.2 ⟨i, v, hv, rfl⟩)
        refine ⟨⟨h1.1, h1.2.trans_lt hτ⟩, fun hvR => hne ?_⟩
        obtain ⟨k, t, ht, hk⟩ := mem_iUnion.1 hvR
        obtain ⟨hjk, ht2⟩ := hgF i (j k) v hv (t, s) ⟨ht, hsq s hs⟩ hk.symm
        obtain rfl := hj hjk
        obtain rfl : t = 1 / 2 := ht2
        exact (hgi k k u₀ hu₀ v hv (he.trans hk)).2.symm
      have hne : u ≠ u₀ := by
        rintro rfl
        exact huR (he ▸ mem_iUnion.2 ⟨i, 1 / 2, by norm_num, rfl⟩)
      rcases hne.lt_or_gt with hlt | hlt
      · refine ⟨g i '' Icc 0 u, ?_, isPreconnected_Icc.image _ (hg i).continuousOn,
          ⟨0, ⟨le_rfl, hu.1⟩, hg0 i⟩, ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩⟩
        rintro _ ⟨v, hv, rfl⟩
        exact key v ⟨hv.1, hv.2.trans hu.2⟩ (hv.2.trans_lt hlt).ne
      · refine ⟨g i '' Icc u 1, ?_, isPreconnected_Icc.image _ (hg i).continuousOn,
          ⟨1, ⟨hu.2, le_rfl⟩, hg1 i⟩, ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩⟩
        rintro _ ⟨v, hv, rfl⟩
        exact key v ⟨hu.1.trans hv.1, hv.2⟩ (hlt.trans_le hv.1).ne'
    refine isPreconnected_of_forall w fun y hy => ?_
    obtain ⟨C, hC, hCc, hyC, hCy, ⟨z, hzC, hzΓ⟩, hline⟩ := h.exists_way_down hB hF hj hρ hy.1.1
      (hy.1.2.trans (by linarith)) (hy.1.2.trans (by linarith)) ((abs_le.2 hs).trans_lt hrρ)
      fun k t ht he => hy.2 (mem_iUnion.2 ⟨k, t, ht, he⟩)
    have hCQ : C ⊆ Q \ R := by
      intro x hx
      have hxQ : x ∈ Q := ⟨hC hx, (hCy x hx).trans_lt hy.1.2⟩
      refine ⟨hxQ, fun hxR => ?_⟩
      obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hxR
      have htr : |t - 1 / 2| < r / 8 := not_le.1 fun h' =>
        hfar k (t, s) ⟨ht, hsq s hs⟩ h' (subset_closure hxQ)
      rw [abs_lt] at htr
      exact hline k t ⟨by linarith, by linarith⟩ hx
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hzΓ
    obtain ⟨D, hD, hDc, hwD, huD⟩ := hleg i u hu (hCQ hzC).2
    exact ⟨C ∪ D, union_subset hCQ hD, .inr hwD, .inl hyC, hCc.union _ hzC huD hDc⟩
  · rintro x ⟨hxP, hx⟩
    obtain ⟨C, hC, h1⟩ := hisl τ hτ (by linarith) x hxP fun hxK => hx (by
      rcases hxK.2.lt_or_eq with hlt | heq
      · exact subset_closure ⟨hxK.1, hlt⟩
      · have := h.mem_closure hB hxK.1 (hτ.trans_eq heq.symm) (by linarith)
        rwa [heq] at this)
    exact ⟨C, hC.trans (sdiff_subset_sdiff_right hQK), h1⟩
  · have hAK : A = K (2 * τ) := hA
    have hAc : IsClosed A := hAK ▸ hKc _ hτε.le
    have hl : ∀ E, (∀ y ∈ E, y ∈ Y) → ∀ z ∈ P \ A, ∃ C ⊆ P \ A, IsPreconnected C ∧
        ∀ᶠ y in 𝓝 z, y ∈ P \ A ∪ E → y ∈ C := fun E hE z hz => by
      obtain ⟨C, hC, hCc, hCz⟩ := exists_isPreconnected_closedPage hB (hPY hz.1)
        (inter_mem (hAc.isOpen_compl.mem_nhds hz.2) (hBc.isOpen_compl.mem_nhds hz.1.2))
      exact ⟨C, fun y hy => ⟨hYP y (hC hy).2 (hC hy).1.2, (hC hy).1.1⟩, hCc,
        hCz.mono fun y hy h' => hy (h'.elim (fun h' => hPY h'.1) (hE y))⟩
    intro x hx
    obtain ⟨C, hC, hCc, hxC, hCB⟩ := hisl (2 * τ) (by linarith) le_rfl x hx.1 (hAK ▸ hx.2)
    obtain ⟨k⟩ := ‹Nonempty κ›
    have hw := hzero (g k 0) (mem_iUnion.2 ⟨k, 0, by simp, rfl⟩)
    refine ⟨nonempty_closure_connectedComponentIn_inter hCc (fun y hy => ?_) hxC hx hCB
      (hl B fun y hy => .inl hy), nonempty_closure_connectedComponentIn_inter hP (fun y hy => ?_)
      hx.1 hx ⟨g k 0, hw.1.2, hAK ▸ ⟨hw.1, hw.2.trans_le (by linarith)⟩⟩
      (hl A fun y hy => hPY (hAK.le hy).1.2)⟩
    · exact or_iff_not_imp_right.2 fun hyB => ⟨hYP y (hC hy).1 hyB, hAK ▸ (hC hy).2⟩
    · exact or_iff_not_imp_right.2 fun hyA => ⟨hy, hyA⟩

end FurtherProofs.ContactClass
