/-
The open book of a manifold which is cut along two pages and glued again by a monodromy.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcCode
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageTurn

/-!
# Changing the monodromy

The open book with trivial monodromy is cut along the surface of the pages `0` and `1 / 2` and glued
again by a map of the page on the page `0`.  The result is the open book of this map.

## Main results

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.isOrientedBook`: the open book.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FarFloer.Contact (spaceCoord)
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The monodromies move points inside the page. -/
theorem movedPart_subset_pageInterior (n : ℕ) : movedPart n ⊆ pageInterior n := by
  intro p hp
  refine ⟨?_, fun k => by linarith [hp.2.2.2 k]⟩
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by positivity)]
  have h₁ := abs_le.1 hp.2.2.1
  have h₂ := hp.1
  have h₃ := hp.2.1
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat]
  nlinarith

namespace TrivialBookDiagram

variable (D : TrivialBookDiagram n) (Ψ : PageIsotopy n)

/-- The surface meets the moved part of the slab in the page `0`. -/
theorem mem_movedPart_of_mem_image {p : ℂ} (hp : p ∈ page n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : D.level (D.book (p, t)) = 0)
    (h' : D.book (p, t) ∈ D.slabChart '' slabBox (movedPart n) D.height) :
    p ∈ movedPart n ∧ (t = 0 ∨ t = 1) := by
  obtain ⟨x, hx, e⟩ := h'
  have hx₂ : x 2 = 0 := by
    rw [← D.isSlabChart.apply_eq x ⟨D.movedPart_subset hx.1, hx.2⟩, e, h]
  have e₁ : spaceCoord.symm ((spaceCoord x).1, 0) = x := by
    rw [← hx₂]
    exact spaceCoord.symm_apply_apply x
  have hq := movedPart_subset_pageInterior n hx.1
  have e₂ : D.book ((spaceCoord x).1, 0) = D.book (p, t) := by
    rw [D.book_zero _ hx.1, e₁, e]
  rcases (D.isBookMap.eq_iff (x := ((spaceCoord x).1, 0)) (y := (p, t))
    ⟨pageInterior_subset_page n hq, left_mem_Icc.2 zero_le_one⟩ ⟨hp, ht⟩).1 e₂ with h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hx.1, .inl rfl⟩
  · exact absurd hq h.2
  · exact absurd h.1 zero_ne_one
  · have e₃ : (spaceCoord x).1 = p := (Prod.mk.inj h.2).1
    exact ⟨e₃ ▸ hx.1, .inr h.1⟩

/-- The action of a monodromy on the page `0`. -/
theorem slabTwist_book_zero {p : ℂ} (hp : p ∈ page n) :
    slabTwist D.slabChart D.region D.height (Ψ.toFun 1) (D.book (p, 0)) =
      D.book (Ψ.toFun 1 p, 0) := by
  have hoff : ∀ q ∉ movedPart n, Ψ.toFun 1 q = q := fun q hq => Ψ.toFun_one_of_notMem hq
  by_cases hm : p ∈ movedPart n
  · have hx : spaceCoord.symm (p, (0 : ℝ)) ∈ slabBox D.region D.height :=
      ⟨by simpa using D.movedPart_subset hm, by
        rw [show spaceCoord.symm (p, (0 : ℝ)) 2 = 0 from
          congrArg Prod.snd (spaceCoord.apply_symm_apply (p, (0 : ℝ))), abs_zero]
        exact D.height_pos⟩
    rw [D.book_zero p hm, D.isSlabChart.slabTwist_apply _ hx, D.book_zero _ (mem_of_eq_off
      subset_rfl (Function.LeftInverse.injective (Ψ.inv_toFun 1)) hoff hm), planeMap,
      spaceCoord.apply_symm_apply]
    rfl
  · have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    rw [D.isSlabChart.slabTwist_of_notMem hoff fun h => hm (D.mem_movedPart_of_mem_image hp ht
      (D.level_book_eq_zero p hp 0 ht (.inl rfl)) h).1, hoff p hm]

theorem level_book_nonpos {p : ℂ} (hp : p ∈ page n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    D.level (D.book (p, t)) ≤ 0 := by
  by_cases h : t = 0 ∨ t = 1 / 2 ∨ p ∉ pageInterior n
  · exact (D.level_book_eq_zero p hp t ⟨ht.1, ht.2.trans (by norm_num)⟩ h).le
  · push Not at h
    exact (D.level_book_neg p h.2.2 t ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2.1⟩).le

theorem level_book_nonneg {p : ℂ} (hp : p ∈ page n) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    0 ≤ D.level (D.book (p, t)) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  by_cases h : t = 1 / 2 ∨ p ∉ pageInterior n
  · exact (D.level_book_eq_zero p hp t ht' (.inr h)).ge
  · push Not at h
    rcases eq_or_lt_of_le ht.2 with rfl | h₁
    · rw [(D.isBookMap.eq_iff (x := (p, 1)) (y := (p, 0)) ⟨hp, ht'⟩
        ⟨hp, left_mem_Icc.2 zero_le_one⟩).2 (.inr (.inr (.inl ⟨rfl, rfl⟩)))]
      exact (D.level_book_eq_zero p hp 0 (left_mem_Icc.2 zero_le_one) (.inl rfl)).ge
    · exact (D.level_book_pos p h.2 t ⟨lt_of_le_of_ne ht.1 h.1.symm, h₁⟩).le

/-- The surface meets the pages with numbers greater than `1 / 2` in their boundary and in the page
`1`, which is the page `0`. -/
theorem book_eq_of_level_nonpos {p : ℂ} (hp : p ∈ page n) {t : ℝ} (ht : t ∈ Ioc (1 / 2 : ℝ) 1)
    (h : D.level (D.book (p, t)) ≤ 0) :
    D.book (p, t) = D.book (p, 0) ∧ (t = 1 ∨ p ∉ pageInterior n) := by
  have h₁ : t = 1 ∨ p ∉ pageInterior n := by
    by_contra hc
    push Not at hc
    exact h.not_gt (D.level_book_pos p hc.2 t ⟨ht.1, lt_of_le_of_ne ht.2 hc.1⟩)
  refine ⟨(D.isBookMap.eq_iff (x := (p, t)) (y := (p, 0)) ⟨hp, by linarith [ht.1], ht.2⟩
    ⟨hp, left_mem_Icc.2 zero_le_one⟩).2 ?_, h₁⟩
  rcases h₁ with rfl | h₁
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inl ⟨rfl, h₁⟩)

/-- **Changing the monodromy**: the manifold cut along two pages and glued again by a map of the
page is the open book of this map. -/
theorem isOrientedBook {d : ℝ} (hd : 0 < d) {N : BordismB.ClosedOrientedManifold 3}
    {j₁ j₂ : D.space.carrier → N.carrier} {k : N.carrier → ℝ}
    (H : IsLevelGluing D.space N D.level d
      (slabTwist D.slabChart D.region D.height (Ψ.toFun 1)) j₁ j₂ k) :
    IsOrientedBook n (Ψ.toFun 1) N.orientation := by
  set Φ : ℂ × ℝ → N.carrier := fun x => if x.2 ≤ 1 / 2 then j₁ (D.book x) else j₂ (D.book x) with hΦ
  have hΦ₁ : ∀ x : ℂ × ℝ, x.2 ≤ 1 / 2 → Φ x = j₁ (D.book x) := fun x hx => if_pos hx
  have hΦ₂ : ∀ x : ℂ × ℝ, 1 / 2 < x.2 → Φ x = j₂ (D.book x) := fun x hx => if_neg hx.not_ge
  have hhalf : ∀ p ∈ page n, j₁ (D.book (p, 1 / 2)) = j₂ (D.book (p, 1 / 2)) := fun p hp => by
    have h₀ := D.level_book_eq_zero p hp (1 / 2) (by norm_num) (.inr (.inl rfl))
    rw [H.snd_eq _ (by rw [h₀, abs_zero]; exact hd), D.isSlabChart.slabTwist_of_notMem
      (fun q hq => Ψ.toFun_one_of_notMem hq) fun h => ?_]
    have := (D.mem_movedPart_of_mem_image hp (by norm_num) h₀ h).2
    norm_num at this
  have hoff' : ∀ p ∉ movedPart n, Ψ.toFun 1 p = p := fun p hp => Ψ.toFun_one_of_notMem hp
  have hinj : Function.Injective (Ψ.toFun 1) := Function.LeftInverse.injective (Ψ.inv_toFun 1)
  have hmap : ∀ p ∈ page n, Ψ.toFun 1 p ∈ page n := fun p hp =>
    mem_of_eq_off ((movedPart_subset_pageInterior n).trans (pageInterior_subset_page n)) hinj hoff'
      hp
  have hoff : ∀ p ∉ pageInterior n, Ψ.toFun 1 p = p := fun p hp =>
    Ψ.toFun_one_of_notMem fun h => hp (movedPart_subset_pageInterior n h)
  -- the glued points
  have hglue : ∀ p ∈ page n, j₂ (D.book (p, 0)) = j₁ (D.book (Ψ.toFun 1 p, 0)) := fun p hp => by
    have h₀ := D.level_book_eq_zero p hp 0 (by norm_num) (.inl rfl)
    rw [H.snd_eq _ (by rw [h₀, abs_zero]; exact hd), D.slabTwist_book_zero Ψ hp]
  have hcross : ∀ p ∈ page n, ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ q ∈ page n, ∀ t ∈ Ioc (1 / 2 : ℝ) 1,
      (j₁ (D.book (p, s)) = j₂ (D.book (q, t)) ↔
        (p = q ∧ p ∉ pageInterior n) ∨ (t = 1 ∧ (p, s) = (Ψ.toFun 1 q, 0))) := by
    intro p hp s hs q hq t ht
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    constructor
    · intro h
      have h₁ := congrArg k h
      rw [H.apply_fst _ ((D.level_book_nonpos hp hs).trans_lt hd),
        H.apply_snd _ ((neg_lt_zero.2 hd).trans_le (D.level_book_nonneg hq ⟨ht.1.le, ht.2⟩))] at h₁
      obtain ⟨e, h₂⟩ := D.book_eq_of_level_nonpos hq ht (h₁ ▸ D.level_book_nonpos hp hs)
      rw [e, hglue q hq] at h
      have h₃ := H.injOn_fst ((D.level_book_nonpos hp hs).trans_lt hd)
        ((D.level_book_nonpos (hmap q hq) (by norm_num)).trans_lt hd) h
      rcases (D.isBookMap.eq_iff (x := (p, s)) (y := (Ψ.toFun 1 q, 0)) ⟨hp, hs'⟩
        ⟨hmap q hq, h0⟩).1 h₃ with h₄ | h₄ | h₄ | h₄
      · rcases h₂ with h₂ | h₂
        · exact .inr ⟨h₂, h₄⟩
        · rw [hoff q h₂] at h₄
          have e₁ : p = q := (Prod.mk.inj h₄).1
          exact .inl ⟨e₁, e₁ ▸ h₂⟩
      · have e₁ : p = Ψ.toFun 1 q := h₄.1
        have h₅ : q ∉ movedPart n := fun hm => h₄.2 (movedPart_subset_pageInterior n
          (e₁ ▸ mem_of_eq_off subset_rfl hinj hoff' hm))
        exact .inl ⟨e₁.trans (hoff' q h₅), h₄.2⟩
      · have : s = 1 := h₄.1
        linarith [hs.2]
      · exact absurd h₄.1 zero_ne_one
    · rintro (⟨rfl, hb⟩ | ⟨rfl, h⟩)
      · have e₁ : ∀ u ∈ Icc (0 : ℝ) 1, D.book (p, u) = D.book (p, 0) := fun u hu =>
          (D.isBookMap.eq_iff (x := (p, u)) (y := (p, 0)) ⟨hp, hu⟩ ⟨hp, h0⟩).2
            (.inr (.inl ⟨rfl, hb⟩))
        rw [e₁ s hs', e₁ t ht', hglue p hp, hoff p hb]
      · rw [h, (D.isBookMap.eq_iff (x := (q, 1)) (y := (q, 0)) ⟨hq, ht'⟩ ⟨hq, h0⟩).2
          (.inr (.inr (.inl ⟨rfl, rfl⟩))), hglue q hq]
  have hbook : IsBookMap n (Ψ.toFun 1) Φ := by
    refine ⟨?_, fun y => ?_, fun {x y} hx hy => ?_⟩
    · have hc := (isCompact_page n).isClosed
      have e : page n ×ˢ Icc (0 : ℝ) 1 =
          page n ×ˢ Icc (0 : ℝ) (1 / 2) ∪ page n ×ˢ Icc (1 / 2 : ℝ) 1 := by
        rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
      rw [e]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (hc.prod isClosed_Icc) (hc.prod isClosed_Icc)
      · refine ContinuousOn.congr (f := fun x => j₁ (D.book x)) (fun x hx => ?_) fun x hx =>
          hΦ₁ x hx.2.2
        exact ((H.isLocalDiffeomorphAt_fst _ ((D.level_book_nonpos hx.1 hx.2).trans_lt hd)
          ).contMDiffAt.continuousAt.comp_continuousWithinAt
          ((D.isBookMap.continuousOn x ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩).mono
            (e ▸ subset_union_left)))
      · refine ContinuousOn.congr (f := fun x => j₂ (D.book x)) (fun x hx => ?_) fun x hx => ?_
        · exact ((H.isLocalDiffeomorphAt_snd _ ((neg_lt_zero.2 hd).trans_le
            (D.level_book_nonneg hx.1 hx.2))).contMDiffAt.continuousAt.comp_continuousWithinAt
            ((D.isBookMap.continuousOn x ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩).mono
              (e ▸ subset_union_right)))
        · rcases eq_or_lt_of_le hx.2.1 with h | h
          · obtain ⟨p, t⟩ := x
            obtain rfl : 1 / 2 = t := h
            rw [hΦ₁ _ le_rfl, hhalf p hx.1]
          · exact hΦ₂ x h
    · rcases le_or_gt (k y) 0 with hy | hy
      · obtain ⟨z, hz, rfl⟩ := H.exists_fst y (hy.trans_lt hd)
        rw [H.apply_fst z hz] at hy
        obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := D.isBookMap.exists_eq z
        rcases le_or_gt t (1 / 2) with h | h
        · exact ⟨(p, t), ⟨hp, ht⟩, hΦ₁ _ h⟩
        · refine ⟨(p, 0), ⟨hp, left_mem_Icc.2 zero_le_one⟩, ?_⟩
          rw [hΦ₁ _ (by norm_num), (D.book_eq_of_level_nonpos hp ⟨h, ht.2⟩ hy).1]
      · obtain ⟨z, hz, rfl⟩ := H.exists_snd y ((neg_lt_zero.2 hd).trans hy)
        rw [H.apply_snd z hz] at hy
        obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := D.isBookMap.exists_eq z
        refine ⟨(p, t), ⟨hp, ht⟩, hΦ₂ _ (lt_of_not_ge fun h => hy.not_ge ?_)⟩
        exact D.level_book_nonpos hp ⟨ht.1, h⟩
    · obtain ⟨p, s⟩ := x
      obtain ⟨q, t⟩ := y
      have hs : s ∈ Icc (0 : ℝ) 1 := hx.2
      have ht : t ∈ Icc (0 : ℝ) 1 := hy.2
      rcases le_or_gt s (1 / 2) with h₁ | h₁ <;> rcases le_or_gt t (1 / 2) with h₂ | h₂
      · rw [hΦ₁ _ h₁, hΦ₁ _ h₂, H.injOn_fst.eq_iff
          ((D.level_book_nonpos hx.1 ⟨hs.1, h₁⟩).trans_lt hd)
          ((D.level_book_nonpos hy.1 ⟨ht.1, h₂⟩).trans_lt hd), D.isBookMap.eq_iff hx hy]
        have hs₁ : s ≠ 1 := by linarith
        have ht₁ : t ≠ 1 := by linarith
        simp [hs₁, ht₁]
      · rw [hΦ₁ _ h₁, hΦ₂ _ h₂, hcross p hx.1 s ⟨hs.1, h₁⟩ q hy.1 t ⟨h₂, ht.2⟩]
        have hs₁ : s ≠ 1 := by linarith
        have hst : s ≠ t := by linarith
        simp [hs₁, hst]
      · rw [hΦ₂ _ h₁, hΦ₁ _ h₂, eq_comm, hcross q hy.1 t ⟨ht.1, h₂⟩ p hx.1 s ⟨h₁, hs.2⟩]
        have ht₁ : t ≠ 1 := by linarith
        have hst : s ≠ t := by linarith
        have e : q = p ∧ q ∉ pageInterior n ↔ p = q ∧ p ∉ pageInterior n :=
          ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩
        simp [ht₁, hst, e]
      · rw [hΦ₂ _ h₁, hΦ₂ _ h₂, H.injOn_snd.eq_iff
          ((neg_lt_zero.2 hd).trans_le (D.level_book_nonneg hx.1 ⟨h₁.le, hs.2⟩))
          ((neg_lt_zero.2 hd).trans_le (D.level_book_nonneg hy.1 ⟨h₂.le, ht.2⟩)),
          D.isBookMap.eq_iff hx hy]
        have hs₁ : s ≠ 0 := by linarith
        have ht₁ : t ≠ 0 := by linarith
        simp [hs₁, ht₁]
  obtain ⟨y, hy, hy', ht, hev⟩ := D.exists_preservesAt_book
  refine ⟨Φ, hbook, y, hy, hy', ⟨ht.1, ht.2.trans (by norm_num)⟩, ?_⟩
  have h₁ : ∀ᶠ z in 𝓝 y, (slab z).1 ∈ pageInterior n ∧ (slab z).2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    (continuous_slab.fst.continuousAt.eventually_mem ((isOpen_pageInterior n).mem_nhds hy)).and
      (continuous_slab.snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht))
  filter_upwards [h₁.eventually_nhds, hev] with z hz hz'
  have h₂ : (fun z => Φ (slab z)) =ᶠ[𝓝 z] j₁ ∘ fun z => D.book (slab z) :=
    hz.mono fun v hv => hΦ₁ _ hv.2.2.le
  have h₃ : D.level (D.book (slab z)) < d := (D.level_book_neg _ hz.self_of_nhds.1 _
    hz.self_of_nhds.2).trans hd
  have h₄ := (H.isLocalDiffeomorphAt_fst _ h₃).contMDiffAt
  refine ⟨(h₄.comp z hz'.1).congr_of_eventuallyEq h₂,
    Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ h₂.symm⟩
  exact Manifold.Orientation.PreservesAt.comp (g := j₁)
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 (H.preservesAt_fst _ h₃)) hz'.2
    (h₄.mdifferentiableAt (by simp)) (hz'.1.mdifferentiableAt (by simp))

end TrivialBookDiagram

end FurtherProofs.KuperbergHennings

end
