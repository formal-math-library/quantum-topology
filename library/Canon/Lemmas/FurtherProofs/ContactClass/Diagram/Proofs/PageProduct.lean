/-
The product of a cut page with an interval, collapsed along the binding, is a cut ball.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBall
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Disc
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Lens

/-!
# Half an open book as a cut ball

A map of the product of a closed page with the unit interval that is constant along the interval
over the binding and injective elsewhere has as image a half of an open book.  If the page is cut
by arcs into a disc, the products of the arcs with the interval are discs that cut the half into
a ball: the lens over the cut page that is flat over the binding.

## Main definitions

* `FurtherProofs.ContactClass.IsPageProduct B Y P`: the map is such a product.

## Main results

* `FurtherProofs.ContactClass.IsPageProduct.exists_isBallCut`: the cut ball.
-/

open Set Metric Function Topology FarFloer.Contact BorderedFloer.Gluing

noncomputable section

namespace FurtherProofs.ContactClass

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M]

/-- The map `P` of the product of the closed page `Y` with the unit interval is constant along the
interval over the binding `B` and injective elsewhere. -/
structure IsPageProduct (B Y : Set M) (P : M × ℝ → M) : Prop where
  /-- The binding lies in the closed page. -/
  subset : B ⊆ Y
  /-- The map is continuous. -/
  continuousOn : ContinuousOn P (Y ×ˢ Icc 0 1)
  /-- Over the binding nothing moves. -/
  apply_of_mem : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, P (y, t) = y
  /-- Elsewhere the values are off the binding. -/
  notMem : ∀ y ∈ Y \ B, ∀ t ∈ Icc (0 : ℝ) 1, P (y, t) ∉ B
  /-- Elsewhere the map is injective. -/
  injOn : InjOn P ((Y \ B) ×ˢ Icc 0 1)

namespace IsPageProduct

variable {B Y : Set M} {P : M × ℝ → M} (h : IsPageProduct B Y P)

include h

/-- Two points with one value are equal, or lie over one point of the binding. -/
theorem eq_of_apply_eq {y y' : M} {t t' : ℝ} (hy : y ∈ Y) (hy' : y' ∈ Y) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (he : P (y, t) = P (y', t')) : y = y' ∧ (y ∉ B → t = t') := by
  by_cases hB : y ∈ B
  · refine ⟨?_, fun hn => absurd hB hn⟩
    rw [h.apply_of_mem y hB t ht] at he
    have hB' : y' ∈ B := by
      by_contra hn
      exact h.notMem y' ⟨hy', hn⟩ t' ht' (he ▸ hB)
    rw [he, h.apply_of_mem y' hB' t' ht']
  · have hB' : y' ∉ B := fun hn => h.notMem y ⟨hy, hB⟩ t ht (by
      rwa [he, h.apply_of_mem y' hn t' ht'])
    have := h.injOn (show (y, t) ∈ (Y \ B) ×ˢ Icc (0 : ℝ) 1 from ⟨⟨hy, hB⟩, ht⟩)
      (show (y', t') ∈ (Y \ B) ×ˢ Icc (0 : ℝ) 1 from ⟨⟨hy', hB'⟩, ht'⟩) he
    exact ⟨congrArg Prod.fst this, fun _ => congrArg Prod.snd this⟩

end IsPageProduct

/-- The relative height of a point of the disc over its first coordinate. -/
def discHeight (z : E2) : ℝ :=
  z 1 / √(1 - z 0 ^ 2)

theorem norm_sq_plane (z : E2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- In the disc the first coordinate lies in the interval, and the height is the relative height
times the half width. -/
theorem discHeight_spec {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    z 0 ∈ Icc (-1 : ℝ) 1 ∧ discHeight z ∈ Icc (-1 : ℝ) 1 ∧
      √(1 - z 0 ^ 2) * discHeight z = z 1 := by
  have h1 : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_plane]
    exact pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz)
  have h0 : 0 ≤ 1 - z 0 ^ 2 := (sq_nonneg (z 1)).trans (le_sub_iff_add_le'.2 h1)
  refine ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (z 1)])), ?_, ?_⟩
  · have h2 : |z 1| ≤ √(1 - z 0 ^ 2) := Real.abs_le_sqrt (le_sub_iff_add_le'.2 h1)
    refine abs_le.1 ?_
    rw [discHeight, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ h2 (Real.sqrt_nonneg _)
  · rcases eq_or_lt_of_le h0 with h | h
    · have hz1 : z 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm ((le_sub_iff_add_le'.2 h1).trans_eq h.symm) (sq_nonneg _))
      rw [← h, hz1, Real.sqrt_zero, zero_mul]
    · rw [discHeight, mul_div_cancel₀ _ (Real.sqrt_pos.2 h).ne']

/-- The points of the disc by the first coordinate and the relative height. -/
def discPoint (p : ℝ × ℝ) : E2 :=
  !₂[p.1, √(1 - p.1 ^ 2) * p.2]

theorem norm_sq_discPoint {s v : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ‖discPoint (s, v)‖ ^ 2 = s ^ 2 + (1 - s ^ 2) * v ^ 2 := by
  rw [norm_sq_plane]
  show s ^ 2 + (√(1 - s ^ 2) * v) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (by nlinarith [hs.1, hs.2])]

/-- The disc is the image of the square. -/
theorem image_discPoint : discPoint '' (Icc (-1) 1 ×ˢ Icc (-1) 1) = closedBall (0 : E2) 1 := by
  ext z
  constructor
  · rintro ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
    refine mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_)
    rw [norm_sq_discPoint hs]
    have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    exact le_sub_iff_add_le'.1 (mul_le_of_le_one_right h1 h2)
  · intro hz
    obtain ⟨h0, hh, he⟩ := discHeight_spec hz
    refine ⟨(z 0, discHeight z), ⟨h0, hh⟩, ?_⟩
    ext k
    fin_cases k
    exacts [rfl, he]

theorem continuous_discPoint : Continuous discPoint := by
  unfold discPoint
  fun_prop

/-- Off the two ends the relative height is the second parameter. -/
theorem discHeight_discPoint {s v : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    discHeight (discPoint (s, v)) = v := by
  show √(1 - s ^ 2) * v / √(1 - s ^ 2) = v
  rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])).ne']

variable {κ : Type*} {B : Set M} {π : M → ℂ} {P : M × ℝ → M} {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ}
  {α : κ → ℝ → M}

/-- **Half an open book is a cut ball.** -/
theorem IsPageProduct.exists_isBallCut (h : IsPageProduct B (B ∪ {q | π q = -1}) P)
    (hQ : IsPageCut B π Q a α) (hB : IsClosed B) (hne : B.Nonempty) :
    ∃ (G : E3 → M) (d : κ × Bool → E2 → E3),
      IsBallCut (P '' ((B ∪ {q | π q = -1}) ×ˢ Icc 0 1)) (P '' ((B ∪ {q | π q = -1}) ×ˢ {0, 1}))
        (fun i => P '' ((α i '' Icc (-1) 1) ×ˢ {0, 1})) G d := by
  set Y := B ∪ {q | π q = -1} with hY
  -- the part of the circle over the binding
  let C : Set ℂ := closedBall 0 1 ∩ Q ⁻¹' B
  have hCc : IsClosed C := hQ.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall hB
  have hCk : IsCompact C := (isCompact_closedBall 0 1).of_isClosed_subset hCc inter_subset_left
  have hC1 : ∀ z ∈ C, ‖z‖ = 1 := fun z hz => ((hQ.mem_iff hz.1).1 hz.2).1
  have hCne : C.Nonempty := by
    obtain ⟨b, hb⟩ := hne
    obtain ⟨x, hx, rfl⟩ := hQ.image_eq.ge (Or.inl hb : b ∈ Y)
    exact ⟨x, hx, hb⟩
  obtain ⟨Θ, hΘ, hΘs⟩ := exists_lensHomeomorph hCk hCne hC1
  let w : ℂ → ℝ := lensHeight C
  have hw0 : ∀ {x : ℂ}, x ∈ closedBall (0 : ℂ) 1 → 0 ≤ w x := fun hx =>
    lensHeight_nonneg (mem_closedBall_zero_iff.1 hx)
  have hwB : ∀ {x : ℂ}, x ∈ closedBall (0 : ℂ) 1 → (w x = 0 ↔ Q x ∈ B) := fun {x} hx => by
    rw [lensHeight_eq_zero_iff hCc hCne hC1 (mem_closedBall_zero_iff.1 hx)]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have hQY : ∀ {x : ℂ}, x ∈ closedBall (0 : ℂ) 1 → Q x ∈ Y := fun hx =>
    hQ.image_eq.le (mem_image_of_mem Q hx)
  -- the points of the lens by a point of the disc and a relative height
  have hlens : ∀ {x : ℂ} {v : ℝ}, x ∈ closedBall (0 : ℂ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      (x, w x * v) ∈ lens C := fun {x v} hx hv => ⟨mem_closedBall_zero_iff.1 hx, by
    show |w x * v| ≤ w x
    rw [abs_mul, abs_of_nonneg (hw0 hx)]
    exact mul_le_of_le_one_right (hw0 hx) (abs_le.2 hv)⟩
  have hmem : ∀ {x : ℂ} {v : ℝ}, x ∈ closedBall (0 : ℂ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      Θ (x, w x * v) ∈ closedBall (0 : E3) 1 := fun hx hv =>
    hΘ.le (mem_image_of_mem Θ (hlens hx hv))
  have hsurj : ∀ {y : E3}, y ∈ closedBall (0 : E3) 1 → ∃ x ∈ closedBall (0 : ℂ) 1,
      ∃ v ∈ Icc (-1 : ℝ) 1, y = Θ (x, w x * v) := fun {y} hy => by
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hΘ.ge hy
    replace hx := mem_closedBall_zero_iff.2 hx
    replace ht : |t| ≤ w x := ht
    refine ⟨x, hx, t / w x, abs_le.1 ?_, ?_⟩
    · rw [abs_div, abs_of_nonneg (hw0 hx)]
      exact div_le_one_of_le₀ ht (hw0 hx)
    · by_cases h0 : w x = 0
      · have ht0 : t = 0 := abs_nonpos_iff.1 (ht.trans_eq h0)
        rw [h0, ht0, zero_mul]
      · rw [mul_div_cancel₀ _ h0]
  let G : E3 → M := fun y => P (Q (Θ.symm y).1, (1 + (Θ.symm y).2 / w (Θ.symm y).1) / 2)
  have hhalf : ∀ {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 → (1 + v) / 2 ∈ Icc (0 : ℝ) 1 := fun hv =>
    ⟨div_nonneg (neg_le_iff_add_nonneg'.1 hv.1) zero_le_two, by linarith [hv.2]⟩
  have hG : ∀ {x : ℂ} {v : ℝ}, x ∈ closedBall (0 : ℂ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      G (Θ (x, w x * v)) = P (Q x, (1 + v) / 2) := fun {x v} hx hv => by
    simp only [G, Θ.symm_apply_apply]
    by_cases h0 : w x = 0
    · have hb := (hwB hx).1 h0
      rw [h.apply_of_mem _ hb _ (hhalf hv), h0]
      exact h.apply_of_mem _ hb _ (by norm_num)
    · rw [mul_div_cancel_left₀ _ h0]
  let d : κ × Bool → E2 → E3 := fun p z => Θ (a p (z 0), w (a p (z 0)) * discHeight z)
  have hside : ∀ p {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → a p s ∈ closedBall (0 : ℂ) 1 := fun p s hs =>
    hQ.side_mem_closedBall p hs
  have hend : ∀ p {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → (w (a p s) = 0 ↔ s = -1 ∨ s = 1) := by
    intro p s hs
    rw [hwB (hside p hs), hQ.mem_iff (hside p hs)]
    constructor
    · rintro ⟨-, h'⟩
      by_contra! hne
      exact h' p ⟨s, ⟨lt_of_le_of_ne hs.1 hne.1.symm, lt_of_le_of_ne hs.2 hne.2⟩, rfl⟩
    · rintro hs'
      refine ⟨hQ.norm_side p s hs, ?_⟩
      rintro q ⟨t, ht, e⟩
      by_cases hqp : q = p
      · subst hqp
        have := hQ.injOn_side q (Ioo_subset_Icc_self ht) hs e
        rcases hs' with rfl | rfl
        exacts [ht.1.ne' this, ht.2.ne this]
      · exact disjoint_left.1 (hQ.disjoint_side hqp) ⟨t, Ioo_subset_Icc_self ht, e⟩ ⟨s, hs, rfl⟩
  have hdp : ∀ p {s v : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      d p (discPoint (s, v)) = Θ (a p s, w (a p s) * v) := fun p s v hs => by
    show Θ (a p s, w (a p s) * discHeight (discPoint (s, v))) = _
    by_cases h0 : w (a p s) = 0
    · rw [h0, zero_mul, zero_mul]
    · have := mt (hend p hs).2 h0
      push Not at this
      rw [discHeight_discPoint ⟨lt_of_le_of_ne hs.1 this.1.symm, lt_of_le_of_ne hs.2 this.2⟩]
  have hdG : ∀ i b {s v : ℝ}, s ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      G (d (i, b) (discPoint (s, v))) = P (α i s, (1 + v) / 2) := fun i b s v hs hv => by
    rw [hdp _ hs, hG (hside _ hs) hv, hQ.apply_side i b s hs]
  have hdisc : ∀ {z : E2}, z ∈ closedBall (0 : E2) 1 → ∃ s ∈ Icc (-1 : ℝ) 1,
      ∃ v ∈ Icc (-1 : ℝ) 1, discPoint (s, v) = z := fun {z} hz => by
    obtain ⟨⟨s, v⟩, ⟨hs, hv⟩, e⟩ := image_discPoint.ge hz
    exact ⟨s, hs, v, hv, e⟩
  have hdisc' : ∀ {s v : ℝ}, s ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      discPoint (s, v) ∈ closedBall (0 : E2) 1 := fun hs hv =>
    image_discPoint.le (mem_image_of_mem discPoint (mk_mem_prod hs hv))
  have hΘs' : ∀ {x : ℂ} {v : ℝ}, x ∈ closedBall (0 : ℂ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      (Θ (x, w x * v) ∈ sphere (0 : E3) 1 ↔ ‖x‖ = 1 ∨ w x * |v| = w x) := fun {x v} hx hv => by
    rw [hΘs _ (hlens hx hv)]
    show ‖x‖ = 1 ∨ |w x * v| = w x ↔ _
    rw [abs_mul, abs_of_nonneg (hw0 hx)]
  refine ⟨G, d, ⟨?_, ?_, ?_, fun p => ?_, fun p z hz => ?_, fun {p q z z'} hz hz' e => ?_,
    fun i z hz => ?_, fun {y y'} hy hy' e => ?_, fun {y} hy => ?_, fun p => ?_⟩⟩
  · refine image_mono (prod_mono_right ?_)
    rintro t (rfl | rfl) <;> norm_num
  · -- continuity
    let f : ℂ × ℝ → E3 := fun q => Θ (q.1, w q.1 * q.2)
    have hf : Continuous f := Θ.continuous.comp (continuous_fst.prodMk
      (((continuous_lensHeight C).comp continuous_fst).mul continuous_snd))
    have hfi : f '' (closedBall 0 1 ×ˢ Icc (-1) 1) = closedBall (0 : E3) 1 := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
        exact hmem hx hv
      · obtain ⟨x, hx, v, hv, rfl⟩ := hsurj hy
        exact ⟨(x, v), ⟨hx, hv⟩, rfl⟩
    rw [← hfi]
    refine BandedDisc.continuousOn_image_of_comp ((isCompact_closedBall _ _).prod isCompact_Icc)
      hf.continuousOn ?_
    have hc : ContinuousOn (fun q : ℂ × ℝ => P (Q q.1, (1 + q.2) / 2))
        (closedBall 0 1 ×ˢ Icc (-1) 1) := by
      refine h.continuousOn.comp (ContinuousOn.prodMk
        (hQ.continuousOn.comp continuousOn_fst fun q hq => hq.1) (by fun_prop)) ?_
      rintro ⟨x, v⟩ ⟨hx, hv⟩
      exact ⟨hQY hx, hhalf hv⟩
    refine hc.congr ?_
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    exact hG hx hv
  · -- the image
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, v, hv, rfl⟩ := hsurj hy
      rw [hG hx hv]
      exact mem_image_of_mem P ⟨hQY hx, hhalf hv⟩
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hQ.image_eq.ge hy
      have hv : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], sub_le_iff_le_add.2
          ((two_mul _).trans_le (add_le_add ht.2 ht.2))⟩
      refine ⟨_, hmem hx hv, ?_⟩
      rw [hG hx hv]
      simp
  · -- the discs are continuous
    rw [← image_discPoint]
    refine BandedDisc.continuousOn_image_of_comp (isCompact_Icc.prod isCompact_Icc)
      continuous_discPoint.continuousOn ?_
    have hc : ContinuousOn (fun q : ℝ × ℝ => Θ (a p q.1, w (a p q.1) * q.2))
        (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
      have ha : ContinuousOn (fun q : ℝ × ℝ => a p q.1) (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
        (hQ.continuousOn_side p).comp continuousOn_fst fun q hq => hq.1
      exact Θ.continuous.comp_continuousOn (ha.prodMk
        (((continuous_lensHeight C).comp_continuousOn ha).mul continuousOn_snd))
    refine hc.congr ?_
    rintro ⟨s, v⟩ ⟨hs, -⟩
    exact hdp p hs
  · obtain ⟨s, hs, v, hv, rfl⟩ := hdisc hz
    rw [hdp p hs, hΘs' (hside p hs) hv]
    exact Or.inl (hQ.norm_side p s hs)
  · -- the discs are embedded and disjoint
    obtain ⟨s, hs, v, hv, rfl⟩ := hdisc hz
    obtain ⟨s', hs', v', hv', rfl⟩ := hdisc hz'
    rw [hdp p hs, hdp q hs'] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Θ.injective e)
    obtain rfl : p = q := by
      by_contra hne
      exact disjoint_left.1 (hQ.disjoint_side hne) ⟨s, hs, rfl⟩ ⟨s', hs', e1.symm⟩
    obtain rfl := hQ.injOn_side p hs hs' e1
    refine ⟨rfl, ?_⟩
    by_cases h0 : w (a p s) = 0
    · have hs1 : 1 - s ^ 2 = 0 := by rcases (hend p hs).1 h0 with rfl | rfl <;> norm_num
      simp only [discPoint, hs1, Real.sqrt_zero, zero_mul]
    · rw [mul_left_cancel₀ h0 e2]
  · obtain ⟨s, hs, v, hv, rfl⟩ := hdisc hz
    rw [hdG i true hs hv, hdG i false hs hv]
  · -- nothing else is identified
    obtain ⟨x, hx, v, hv, rfl⟩ := hsurj hy
    obtain ⟨x', hx', v', hv', rfl⟩ := hsurj hy'
    rw [hG hx hv, hG hx' hv'] at e
    obtain ⟨e1, e2⟩ := h.eq_of_apply_eq (hQY hx) (hQY hx') (hhalf hv) (hhalf hv') e
    have hvv : w x * v = w x * v' := by
      by_cases h0 : w x = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [show v = v' by linarith [e2 (mt (hwB hx).2 h0)]]
    rcases hQ.eq_or_of_apply_eq hx hx' e1 with rfl | ⟨i, b, s, hs, rfl, rfl⟩
    · exact Or.inl (by rw [hvv])
    · refine Or.inr ⟨i, b, discPoint (s, v'), hdisc' hs hv', ?_, ?_⟩
      · rw [hdp _ hs, hvv]
      · rw [hdp _ hs]
  · -- the surface
    obtain ⟨x, hx, v, hv, rfl⟩ := hsurj hy
    rw [hG hx hv, hΘs' hx hv]
    constructor
    · rintro ⟨⟨y', t'⟩, ⟨hy', ht'⟩, e⟩
      have ht'' : t' ∈ Icc (0 : ℝ) 1 := by rcases ht' with rfl | rfl <;> norm_num
      obtain ⟨rfl, e2⟩ := h.eq_of_apply_eq hy' (hQY hx) ht'' (hhalf hv) e
      have hv1 : Q x ∉ B → |v| = 1 := fun hxB => by
        have h1 := e2 hxB
        rcases ht' with rfl | rfl
        · rw [show v = -1 by linarith, abs_neg, abs_one]
        · rw [show v = 1 by linarith, abs_one]
      refine ⟨?_, ?_⟩
      · by_cases hxB : Q x ∈ B
        · exact Or.inl ((hQ.mem_iff hx).1 hxB).1
        · exact Or.inr (by rw [hv1 hxB, mul_one])
      · rintro p ⟨z, hz, ez⟩
        obtain ⟨s, hs, v', hv', rfl⟩ := hdisc (ball_subset_closedBall hz)
        rw [hdp p hs] at ez
        obtain ⟨rfl, e3⟩ := Prod.mk.inj (Θ.injective ez)
        have hn : s ^ 2 + (1 - s ^ 2) * v' ^ 2 < 1 := by
          rw [← norm_sq_discPoint hs]
          exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
        have h0 : w (a p s) ≠ 0 := fun h0 => by
          rcases (hend p hs).1 h0 with rfl | rfl <;> norm_num at hn
        rw [mul_left_cancel₀ h0 e3, ← sq_abs v, hv1 (mt (hwB hx).2 h0)] at hn
        linarith
    · rintro ⟨h1, h2⟩
      by_cases hxB : Q x ∈ B
      · exact ⟨(Q x, 0), ⟨hQY hx, Or.inl rfl⟩, by
          rw [h.apply_of_mem _ hxB _ (by norm_num), h.apply_of_mem _ hxB _ (hhalf hv)]⟩
      have h0 : w x ≠ 0 := mt (hwB hx).1 hxB
      have hv1 : |v| = 1 := by
        by_contra hne
        have h3 := h1.resolve_right fun h' => hne (mul_left_cancel₀ h0 (h'.trans (mul_one _).symm))
        have h4 : ¬ ∀ p, x ∉ a p '' Ioo (-1) 1 := fun h' => hxB ((hQ.mem_iff hx).2 ⟨h3, h'⟩)
        push Not at h4
        obtain ⟨p, s, hs, rfl⟩ := h4
        refine h2 p ⟨discPoint (s, v), ?_, hdp p (Ioo_subset_Icc_self hs)⟩
        refine mem_ball_zero_iff.2 ((sq_lt_one_iff₀ (norm_nonneg _)).1 ?_)
        rw [norm_sq_discPoint (Ioo_subset_Icc_self hs)]
        have h5 : v ^ 2 < 1 := by
          rw [← sq_abs]
          exact pow_lt_one₀ (abs_nonneg v) (lt_of_le_of_ne (abs_le.2 hv) hne) two_ne_zero
        have h6 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        exact lt_sub_iff_add_lt'.1 (mul_lt_of_lt_one_right h6 h5)
      rcases eq_or_eq_neg_of_abs_eq hv1 with rfl | rfl
      · exact ⟨(Q x, 1), ⟨hQY hx, Or.inr rfl⟩, by norm_num⟩
      · exact ⟨(Q x, 0), ⟨hQY hx, Or.inl rfl⟩, by norm_num⟩
  · -- the rims
    obtain ⟨i, b⟩ := p
    have hαB : ∀ s, s = -1 ∨ s = 1 → α i s ∈ B := fun s hs => by
      have hs' : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [← hQ.apply_side i b s hs']
      exact (hwB (hside _ hs')).1 ((hend _ hs').2 hs)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨s, hs, v, hv, rfl⟩ := hdisc (sphere_subset_closedBall hz)
      rw [hdG i b hs hv]
      have hn : s ^ 2 + (1 - s ^ 2) * v ^ 2 = 1 := by
        rw [← norm_sq_discPoint hs, mem_sphere_zero_iff_norm.1 hz, one_pow]
      have hn' : (1 - s ^ 2) * (1 - v ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 hn' with h1 | h1
      · have hs1 : s = -1 ∨ s = 1 := (mul_self_eq_one_iff.1 (by linarith)).symm
        refine ⟨(α i s, 0), ⟨⟨s, hs, rfl⟩, Or.inl rfl⟩, ?_⟩
        rw [h.apply_of_mem _ (hαB s hs1) _ (by norm_num),
          h.apply_of_mem _ (hαB s hs1) _ (hhalf hv)]
      · refine ⟨(α i s, (1 + v) / 2), ⟨⟨s, hs, rfl⟩, ?_⟩, rfl⟩
        rcases mul_self_eq_one_iff.1 (show v * v = 1 by linarith) with rfl | rfl
        · exact Or.inr (by norm_num)
        · exact Or.inl (by norm_num)
    · rintro _ ⟨⟨_, t⟩, ⟨⟨s, hs, rfl⟩, ht⟩, rfl⟩
      have hv : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
      refine ⟨_, ⟨discPoint (s, 2 * t - 1), ?_, rfl⟩, ?_⟩
      · refine mem_sphere_zero_iff_norm.2
          ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
        rw [norm_sq_discPoint hs]
        rcases ht with rfl | rfl <;> ring
      · rw [hdG i b hs hv]
        simp

end FurtherProofs.ContactClass
