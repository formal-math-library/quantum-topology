/-
The ends of a web slide along themselves.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.StraightWebs
import Canon.Lemmas.Jordan.CutHomeomorph

/-!
# The ends of a web slide along themselves

* `FoamCat.Sl2.ThickSegments.HasEnds.isCarried`: homeomorphisms that move only points of uprights.
* `FoamCat.Sl2.ThickSegments.IsWebBetween.exists_slide`: **the heights far above and far below may
be changed by affine functions.**
-/

open Set Filter Topology

noncomputable section

namespace FoamCat.Sl2

/-- A homeomorphism of the plane that moves the points on vertical lines. In the direction `ε` it is
the inverse of an affine function on every line from some height on, and it does not move the points
up to the height `r`. -/
theorem exists_slide_homeomorph {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) (r R : ℝ) :
    ∃ (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (R' : ℝ), (∀ z, (H z).1 = z.1) ∧
      (∀ z w, z.1 = w.1 → z.2 < w.2 → (H z).2 < (H w).2) ∧ (∀ z, ε * z.2 ≤ r → H z = z) ∧
      (∀ z, r ≤ ε * z.2 → r ≤ ε * (H z).2) ∧
      ∀ z, R' ≤ ε * z.2 → R ≤ ε * (H z).2 ∧ a * (H z).2 + f (H z).1 = z.2 := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨c, hc, hca⟩ := exists_between ha
  -- the heights in the direction `ε`, as a function of the old ones
  let K (x w : ℝ) : ℝ := min w r + max (c * max 0 (w - r))
    (min (a * w + ε * f x - r) ((a + 1) * max 0 (w - r)))
  have hle {x w : ℝ} (hw : w ≤ r) : K x w = w := by
    simp only [K]
    rw [min_eq_left hw, max_eq_left (sub_nonpos.2 hw), mul_zero, mul_zero,
      max_eq_left (min_le_right _ _), add_zero]
  have hge {x w : ℝ} (hw : r ≤ w) : K x w = r + max (c * (w - r))
      (min (a * w + ε * f x - r) ((a + 1) * (w - r))) := by
    simp only [K]
    rw [min_eq_right hw, max_eq_right (sub_nonneg.2 hw)]
  have hmono (x : ℝ) : StrictMono (K x) := fun w w' h => by
    rcases le_or_gt w' r with h' | h'
    · rwa [hle h', hle (h.le.trans h')]
    have h₁ : 0 < c * (w' - r) := mul_pos hc (sub_pos.2 h')
    rcases le_or_gt w r with h'' | h''
    · rw [hle h'', hge h'.le]
      have := le_max_left (c * (w' - r)) (min (a * w' + ε * f x - r) ((a + 1) * (w' - r)))
      linarith
    · rw [hge h'.le, hge h''.le]
      have h₂ := mul_lt_mul_of_pos_left h ha
      have h₃ := mul_lt_mul_of_pos_left h hc
      exact (add_lt_add_iff_left r).2
        (max_lt_max (by linarith) (min_lt_min (by linarith) (by linarith)))
  have hK : Continuous fun z : ℂ => K z.re (ε * z.im) := by fun_prop
  have hsurj (x y : ℝ) : ∃ w, K x w = y := by
    rcases le_total y r with h | h
    · exact ⟨y, hle h⟩
    have h₁ : 0 ≤ (y - r) / c := div_nonneg (sub_nonneg.2 h) hc.le
    have h₂ : Continuous (K x) := by fun_prop
    obtain ⟨w, -, hw⟩ := intermediate_value_Icc (le_add_of_nonneg_right h₁) h₂.continuousOn
      (show y ∈ Icc (K x r) (K x (r + (y - r) / c)) from ⟨(hle le_rfl).trans_le h, by
        rw [hge (le_add_of_nonneg_right h₁), add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
        linarith [le_max_left (y - r) (min (a * (r + (y - r) / c) + ε * f x - r)
          ((a + 1) * ((y - r) / c)))]⟩)
    exact ⟨w, hw⟩
  have hcancel {x y : ℝ} (h : ε * x = ε * y) : x = y := by
    simpa [← mul_assoc, hεε] using congrArg (ε * ·) h
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_of_bijective
    (k := fun z => ⟨z.re, ε * K z.re (ε * z.im)⟩)
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (continuous_const.mul hK)))
    ⟨fun z z' h => by
      obtain ⟨h₁, h₂⟩ := Complex.ext_iff.1 h
      simp only at h₁ h₂
      rw [h₁] at h₂
      exact Complex.ext h₁ (hcancel ((hmono _).injective (hcancel h₂))), fun z => by
      obtain ⟨w, hw⟩ := hsurj z.re (ε * z.im)
      refine ⟨⟨z.re, ε * w⟩, ?_⟩
      simp [← mul_assoc, hεε, hw]⟩
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (e.symm.trans G.symm).trans e
  have hH (z : ℝ × ℝ) : (H z).1 = z.1 ∧ K z.1 (ε * (H z).2) = ε * z.2 := by
    have : G (e.symm (H z)) = e.symm z := by simp [H]
    rw [hG] at this
    obtain ⟨h₁, h₂⟩ : (H z).1 = z.1 ∧ ε * K (H z).1 (ε * (H z).2) = z.2 := Complex.ext_iff.1 this
    exact ⟨h₁, by rw [← h₁, ← h₂, ← mul_assoc, hεε, one_mul]⟩
  -- from the height `W` on the homeomorphism is affine
  obtain ⟨W, hRW, hrW, hW₁, hW₂⟩ : ∃ W, R ≤ W ∧ r ≤ W ∧ C + a * r ≤ W ∧
      r - c * r + C ≤ (a - c) * W := by
    refine ⟨max (max R r) (max (C + a * r) ((r - c * r + C) / (a - c))), ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · rw [← div_le_iff₀' (sub_pos.2 hca)]
      simp
  refine ⟨H, r + (a + 1) * (W - r), fun z => (hH z).1, fun z w h h' => ?_, fun z hz => ?_,
    fun z hz => (hmono z.1).le_iff_le.1 (by rwa [hle le_rfl, (hH z).2]), fun z hz => ?_⟩
  · have h₁ := (hH z).2
    have h₂ := (hH w).2
    rw [← h] at h₂
    rcases hε with rfl | rfl
    · have := (hmono z.1).lt_iff_lt.1 (show K z.1 (1 * (H z).2) < K z.1 (1 * (H w).2) by linarith)
      linarith
    · have := (hmono z.1).lt_iff_lt.1 (show K z.1 (-1 * (H w).2) < K z.1 (-1 * (H z).2) by linarith)
      linarith
  · exact Prod.ext (hH z).1 (hcancel ((hmono z.1).injective ((hH z).2.trans (hle hz).symm)))
  · have h₁ : K z.1 W ≤ K z.1 (ε * (H z).2) := by
      rw [(hH z).2, hge hrW]
      have h₂ := mul_le_mul_of_nonneg_right hca.le (sub_nonneg.2 hrW)
      have h₃ : max (c * (W - r)) (min (a * W + ε * f z.1 - r) ((a + 1) * (W - r))) ≤
          (a + 1) * (W - r) := max_le (by linarith) (min_le_right _ _)
      linarith
    have h₂ := (hmono z.1).le_iff_le.1 h₁
    refine ⟨hRW.trans h₂, hcancel ?_⟩
    have hf' : |ε * f z.1| ≤ C := by
      rw [abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
      exact hfC _
    obtain ⟨h₃, h₄⟩ := abs_le.1 hf'
    have h₅ := mul_le_mul_of_nonneg_left h₂ (sub_pos.2 hca).le
    rw [← (hH z).2, (hH z).1, hge (hrW.trans h₂), min_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring

namespace ThickSegments

variable {m : ℕ} {S : ThickSegments} {ℓ ℓ₁ : Labels m} {A : Set ℝ}

/-- A homeomorphism that moves only points of uprights, along these lines, carries the web onto
itself. -/
theorem HasEnds.isCarried (h : S.HasEnds ℓ A) (hA : A.OrdConnected) (hS : S.IsEmbedded)
    {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h₁ : ∀ z, (H z).1 = z.1)
    (h₂ : ∀ z w, z.1 = w.1 → z.2 < w.2 → (H z).2 < (H w).2) {U : Set ℝ} (hU : IsOpen U)
    (h₃ : ∀ z : ℝ × ℝ, z.2 ∈ U → H z = z) (h₄ : ∀ z : ℝ × ℝ, z.2 ∉ U → z.2 ∈ A ∧ (H z).2 ∈ A) :
    IsCarried H S S := by
  refine isCarried_of_follows hS hS (fun z => ?_) fun e f σ a b ha hab hb ⟨τ, _, hτ, hσ⟩ => ?_
  · by_cases hz : z.2 ∈ U
    · rw [h₃ z hz]
    · rw [h.mem_support_iff (h₄ z hz).1, h.mem_support_iff (h₄ z hz).2, h₁]
  by_cases hlow : ∃ u ∈ Ioo a b, (S.point e u).2 ∈ U
  · obtain ⟨u, hu, hy⟩ := hlow
    have hc : ∀ᶠ v in 𝓝 u, (S.point e v).2 ∈ U :=
      ((continuous_snd.comp AffineMap.lineMap_continuous).tendsto u).eventually (hU.mem_nhds hy)
    obtain ⟨v, hv, huv⟩ :=
      ((hc.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu.2)).exists
    have hu' := Ioo_subset_Icc_self hu
    have hv' : v ∈ Icc a b := ⟨hu.1.le.trans huv.1.le, huv.2.le⟩
    have e₁ := (hτ u hu').2.trans (h₃ _ hy)
    have e₂ := (hτ v hv').2.trans (h₃ _ hv)
    have hm (w : ℝ) (hw : w ∈ Icc a b) : S.point e w ∈ S.carrier e :=
      mem_carrier.2 ⟨w, ⟨ha.trans hw.1, hw.2.trans hb⟩, rfl⟩
    obtain rfl : e = f := hS.eq_of_mem ((hS.point_injective e).ne huv.1.ne) (hm u hu') (hm v hv')
      (mem_carrier.2 ⟨_, (hτ u hu').1, e₁⟩) (mem_carrier.2 ⟨_, (hτ v hv').1, e₂⟩)
    refine ⟨rfl, ?_⟩
    cases σ
    · have h₅ := (show StrictAntiOn τ _ from hσ) hu' hv' huv.1
      rw [hS.point_injective e e₁, hS.point_injective e e₂] at h₅
      exact absurd huv.1 h₅.not_gt
    · rfl
  · push Not at hlow
    obtain ⟨u, hau, hub⟩ := exists_between hab
    obtain ⟨v, huv, hvb⟩ := exists_between hub
    obtain ⟨hu₁, hu₂⟩ := h₄ _ (hlow u ⟨hau, hub⟩)
    obtain ⟨hv₁, hv₂⟩ := h₄ _ (hlow v ⟨hau.trans huv, hvb⟩)
    obtain ⟨hτu, eu : S.point f (τ u) = H (S.point e u)⟩ := hτ u ⟨hau.le, hub.le⟩
    obtain ⟨hτv, ev : S.point f (τ v) = H (S.point e v)⟩ := hτ v ⟨(hau.trans huv).le, hvb.le⟩
    obtain ⟨-, s, hs, hs₁, hs₂⟩ :=
      h.exists_label hA (ha.trans hau.le) huv.le (hvb.le.trans hb) hu₁ hv₁
    rw [← eu] at hu₂
    rw [← ev] at hv₂
    cases σ
    · have h₅ := h.snd_lt hA hS hτv.1 ((show StrictAntiOn τ _ from hσ) ⟨hau.le, hub.le⟩
        ⟨(hau.trans huv).le, hvb.le⟩ huv) hτu.2 hv₂ hu₂
      rw [eu, ev] at h₅
      exact absurd (h₂ _ _ (hs₂.trans hs₁.symm)
        (h.snd_lt hA hS (ha.trans hau.le) huv (hvb.le.trans hb) hu₁ hv₁)) h₅.not_gt
    · obtain ⟨-, s', hs', hs₁', -⟩ := h.exists_label hA hτu.1 ((show StrictMonoOn τ _ from hσ)
        ⟨hau.le, hub.le⟩ ⟨(hau.trans huv).le, hvb.le⟩ huv).le hτv.2 hu₂ hv₂
      rw [eu, h₁, hs₁] at hs₁'
      obtain rfl : s = s' := Fin.ext (by exact_mod_cast add_right_cancel hs₁')
      exact ⟨hs'.symm.trans hs, rfl⟩

/-- **The ends of a web slide along themselves.** A homeomorphism of the plane carries the web onto
itself and is the inverse of an affine function on every vertical line far above and far below. -/
theorem IsWebBetween.exists_slide (h : S.IsWebBetween ℓ ℓ₁) {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) (hgC : ∀ x, |g x| ≤ C)
    (R : ℝ) : ∃ (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (R' : ℝ), IsCarried H S S ∧
      (∀ z, R' ≤ z.2 → R ≤ (H z).2 ∧ ((H z).1, a * (H z).2 + f (H z).1) = z) ∧
      ∀ z, z.2 ≤ -R' → (H z).2 ≤ -R ∧ ((H z).1, a * (H z).2 + g (H z).1) = z := by
  obtain ⟨R₁, h₁⟩ := h.above
  obtain ⟨R₂, h₂⟩ := h.below
  obtain ⟨r, hr, hr₁, hr₂⟩ : ∃ r, 0 ≤ r ∧ R₁ ≤ r ∧ -r ≤ R₂ :=
    ⟨max 0 (max R₁ (-R₂)), by simp, by simp, by simp [neg_le]⟩
  obtain ⟨H, Q, p₁, p₂, p₃, p₄, p₅⟩ :=
    exists_slide_homeomorph (.inl rfl) ha hf hfC r (max R 0)
  obtain ⟨H', Q', q₁, q₂, q₃, q₄, q₅⟩ :=
    exists_slide_homeomorph (.inr rfl) ha hg hgC r (max R 0)
  simp only [one_mul, neg_mul] at p₃ p₄ p₅ q₃ q₄ q₅
  refine ⟨H.trans H', max 0 (max Q Q'), (h₁.isCarried ordConnected_Ici h.isEmbedded p₁ p₂
    (isOpen_Iio (a := r)) (fun z hz => p₃ z (le_of_lt hz)) fun z hz => ?_).trans
      (h₂.isCarried ordConnected_Iic h.isEmbedded q₁ q₂ (isOpen_Ioi (a := -r))
        (fun z hz => q₃ z (neg_le.1 (le_of_lt hz))) fun z hz => ?_), fun z hz => ?_, fun z hz => ?_⟩
  · have hz := notMem_Iio.1 hz
    exact ⟨hr₁.trans hz, hr₁.trans (p₄ z hz)⟩
  · have hz := notMem_Ioi.1 hz
    exact ⟨hz.trans hr₂, (le_neg.1 (q₄ z (le_neg.1 hz))).trans hr₂⟩
  · obtain ⟨h₃, h₄⟩ := p₅ z ((le_max_left _ _).trans ((le_max_right _ _).trans hz))
    have h₅ : H' (H z) = H z := q₃ _ (by linarith [le_max_right R 0])
    change R ≤ (H' (H z)).2 ∧ ((H' (H z)).1, a * (H' (H z)).2 + f (H' (H z)).1) = z
    rw [h₅]
    exact ⟨(le_max_left _ _).trans h₃, Prod.ext (p₁ z) h₄⟩
  · have h₃ : H z = z := p₃ z (by linarith [le_max_left 0 (max Q Q')])
    obtain ⟨h₄, h₅⟩ := q₅ z (by linarith [le_max_right 0 (max Q Q'), le_max_right Q Q'])
    change (H' (H z)).2 ≤ -R ∧ ((H' (H z)).1, a * (H' (H z)).2 + g (H' (H z)).1) = z
    rw [h₃]
    exact ⟨by linarith [le_max_left R 0], Prod.ext (q₁ z) h₅⟩

end ThickSegments

end FoamCat.Sl2
