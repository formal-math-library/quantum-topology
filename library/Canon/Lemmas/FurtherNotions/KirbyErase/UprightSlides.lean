/-
Several strands slide over a circle.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.UprightSlide

/-!
# Several strands slide over a circle

Upright strands below a circle slide over it one after the other, the innermost one first.

## Main results

* `FurtherNotions.KirbyErase.exists_uprightSlides`: the slides.
-/

open Set Function Metric Complex Skein FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]

/-- **Several strands slide over a circle**, the innermost one first. -/
theorem exists_uprightSlides {q : ℂ × ℝ → M} {U : Set ℂ}
    {δ ε ρ : ℝ} {s : ℕ → ℝ} {f g : ℕ → ℝ → ℝ} {n : ℕ} (hU : IsOpen U)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ q (U ×ˢ Ioo (-δ) δ)) (hi : InjOn q (U ×ˢ Ioo (-δ) δ))
    (hd : ∀ p ∈ U ×ˢ Ioo (-δ) δ, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) q p))
    (hε : 0 < ε) (hεδ : ε < δ) (hρ : 0 < ρ)
    (hf : ∀ j < n, ContDiff ℝ ∞ (f j)) (hg : ∀ j < n, ContDiff ℝ ∞ (g j))
    (hfg : ∀ j < n, ∀ x, f j x ≤ g j x) (hs : ∀ j < n, ∀ x, s j ≤ |x| → f j x = g j x)
    (hfρ : ∀ j < n, ∀ x, ρ < ‖(x + f j x * I : ℂ)‖) (hgρ : ∀ j < n, ∀ x, ρ < ‖(x + g j x * I : ℂ)‖)
    (hf0 : ∀ j < n, f j 0 < 0) (hg0 : ∀ j < n, 0 < g j 0)
    (hff : ∀ j < n, ∀ i < j, ∀ x, f i x < f j x) (hgg : ∀ j < n, ∀ i < j, ∀ x, g i x < g j x)
    (hUfg : ∀ j < n, ∀ z : ℂ, |z.re| ≤ s j → f j z.re ≤ z.im → z.im ≤ g j z.re → ρ ≤ ‖z‖ → z ∈ U)
    {L : FramedLink (𝓡 3) M}
    (hL : ∀ z ∈ U, ∀ y, |y| < δ →
      (q (z, y) ∈ (L : Set M) ↔ |y| ≤ ε ∧ (‖z‖ = ρ ∨ ∃ j < n, z.im = f j z.re))) :
    ∃ L' : FramedLink (𝓡 3) M,
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsLinkSlide K K') L L' ∧
      (∀ z ∈ U, ∀ y, |y| < δ →
        (q (z, y) ∈ (L' : Set M) ↔ |y| ≤ ε ∧ (‖z‖ = ρ ∨ ∃ j < n, z.im = g j z.re))) ∧
      ∀ x, x ∉ q '' (U ×ˢ Ioo (-δ) δ) → (x ∈ (L' : Set M) ↔ x ∈ (L : Set M)) := by
  -- the strands from `m` on have slid over the circle
  suffices key : ∀ m ≤ n, ∃ L' : FramedLink (𝓡 3) M,
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsLinkSlide K K') L L' ∧
      (∀ z ∈ U, ∀ y, |y| < δ → (q (z, y) ∈ (L' : Set M) ↔
        |y| ≤ ε ∧ (‖z‖ = ρ ∨ (∃ j < m, z.im = f j z.re) ∨ ∃ j < n, m ≤ j ∧ z.im = g j z.re))) ∧
      ∀ x, x ∉ q '' (U ×ˢ Ioo (-δ) δ) → (x ∈ (L' : Set M) ↔ x ∈ (L : Set M)) by
    obtain ⟨L', h1, h2, h3⟩ := key 0 n.zero_le
    exact ⟨L', h1, fun z hz y hy => by simpa using h2 z hz y hy, h3⟩
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    refine ⟨L, .refl _, fun z hz y hy => (hL z hz y hy).trans ?_, fun _ _ => Iff.rfl⟩
    refine and_congr_right' (or_congr_right (or_iff_left ?_).symm)
    rintro ⟨j, h1, h2, -⟩
    exact h1.not_ge h2
  | of_succ j hj ih =>
    obtain ⟨K, h1, h2, h3⟩ := ih
    -- a neighbourhood of the place of the slide without the other strands
    obtain ⟨V, hV⟩ : ∃ V : Set ℂ, V = {z | z ∈ U ∧ (∀ i < j, f i z.re < z.im) ∧
      ∀ i < n, j < i → z.im < g i z.re} := ⟨_, rfl⟩
    have hVU : V ⊆ U := fun z hz => (hV ▸ hz).1
    have hVU' : V ×ˢ Ioo (-δ) δ ⊆ U ×ˢ Ioo (-δ) δ := prod_mono_left hVU
    have hVo : IsOpen V := by
      have e : V = U ∩
          ((⋂ i ∈ Iio j, {z | f i z.re < z.im}) ∩ ⋂ i ∈ Ioo j n, {z | z.im < g i z.re}) := by
        ext z
        simp only [hV, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Iio, mem_Ioo, and_imp]
        exact and_congr_right' (and_congr_right' (forall_congr' fun i => forall_comm))
      rw [e]
      refine hU.inter (((finite_Iio j).isOpen_biInter fun i hi => ?_).inter
        ((finite_Ioo j n).isOpen_biInter fun i hi => ?_))
      · exact isOpen_lt ((hf i (hi.out.trans hj)).continuous.comp continuous_re) continuous_im
      · exact isOpen_lt continuous_im ((hg i hi.2).continuous.comp continuous_re)
    obtain ⟨L', k1, k2, k3⟩ := exists_uprightSlide (q := q) (U := V) (f := f j) (g := g j) hVo
      (hq.mono hVU') (hi.mono hVU') (fun p hp => hd p (hVU' hp)) hε hεδ hρ (hf j hj) (hg j hj)
      (hfg j hj) (hs j hj) (hfρ j hj) (hgρ j hj) (hf0 j hj) (hg0 j hj) (fun z hz h h' hz' => by
        rw [hV]
        exact ⟨hUfg j hj z hz h h' hz', fun i hi => (hff j hj i hi _).trans_le h,
          fun i hi hi' => h'.trans_lt (hgg i hi j hi' _)⟩) (L := K) fun z hz y hy => by
        rw [h2 z (hVU hz) y hy]
        rw [hV] at hz
        refine and_congr_right' (or_congr_right ?_)
        constructor
        · rintro (⟨i, hi, h⟩ | ⟨i, hi, hi', h⟩)
          · obtain hi | rfl := (Nat.lt_succ_iff_lt_or_eq.1 hi)
            · exact absurd h (hz.2.1 i hi).ne'
            · exact h
          · exact absurd h (hz.2.2 i hi hi').ne
        · exact fun h => Or.inl ⟨j, j.lt_succ_self, h⟩
    refine ⟨L', h1.trans _ _ _ k1, fun z hz y hy => ?_, fun x hx => ?_⟩
    · by_cases hzV : z ∈ V
      · rw [k2 z hzV y hy]
        rw [hV] at hzV
        refine and_congr_right' (or_congr_right ?_)
        constructor
        · exact fun h => Or.inr ⟨j, hj, le_rfl, h⟩
        · rintro (⟨i, hi, h⟩ | ⟨i, hi, hi', h⟩)
          · exact absurd h (hzV.2.1 i hi).ne'
          · obtain hi' | rfl := hi'.lt_or_eq
            · exact absurd h (hzV.2.2 i hi hi').ne
            · exact h
      · have hz' : z.im ≠ f j z.re ∧ z.im ≠ g j z.re := by
          simp only [hV, mem_ofPred_eq, not_and_or, not_forall, not_lt, hz, not_true_eq_false,
            false_or, exists_prop] at hzV
          obtain ⟨i, hi, h⟩ | ⟨i, hi, hi', h⟩ := hzV
          · have := h.trans_lt (hff j hj i hi _)
            exact ⟨this.ne, (this.trans_le (hfg j hj _)).ne⟩
          · have := (hgg i hi j hi' _).trans_le h
            exact ⟨((hfg j hj _).trans_lt this).ne', this.ne'⟩
        rw [k3 _ ?_, h2 z hz y hy]
        · refine and_congr_right' (or_congr_right (or_congr ?_ ?_))
          · refine ⟨fun ⟨i, hi, h⟩ => ⟨i, (Nat.lt_succ_iff_lt_or_eq.1 hi).resolve_right ?_, h⟩,
              fun ⟨i, hi, h⟩ => ⟨i, hi.trans j.lt_succ_self, h⟩⟩
            rintro rfl
            exact hz'.1 h
          · refine ⟨fun ⟨i, hi, hi', h⟩ => ⟨i, hi, j.le_succ.trans hi', h⟩,
              fun ⟨i, hi, hi', h⟩ => ⟨i, hi, hi'.lt_of_ne ?_, h⟩⟩
            rintro rfl
            exact hz'.2 h
        · rintro ⟨p, hp, e⟩
          obtain rfl := hi (hVU' hp) ⟨hz, abs_lt.1 hy⟩ e
          exact hzV hp.1
    · rw [k3 x fun h => hx (image_mono hVU' h), h3 x hx]

end FurtherNotions.KirbyErase

end
