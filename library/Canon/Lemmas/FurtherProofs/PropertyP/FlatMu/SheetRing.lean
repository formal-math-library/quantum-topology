/-
The values of the section of a neck on the ring in which its sheets are glued.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SheetValues

/-!
# Values on the ring

## Main results

* `FurtherProofs.PropertyP.exists_mem_ringLens`: the part of the ring in the pieces is covered by
  its convex parts.
* `FurtherProofs.PropertyP.IsNeckTransport.dist_up_low`: the values on the two sheets nearly agree
  on the ring.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The part of the ring which lies in the pieces of both sheets is covered by its four convex
parts. -/
theorem exists_mem_ringLens {t : ℝ} {z : ℂ} (h : 1 / 18 < Complex.normSq z)
    (h' : Complex.normSq z < 18 / 256) :
    ((t, z) ∈ ringLens 1 ∧ 1 / 6 < z.re) ∨ ((t, z) ∈ ringLens (-1) ∧ z.re < -(1 / 6)) ∨
      ((t, z) ∈ ringLens Complex.I ∧ 1 / 6 < z.im) ∨
        ((t, z) ∈ ringLens (-Complex.I) ∧ z.im < -(1 / 6)) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by rw [Complex.normSq_apply]; ring
  have key : ∀ {u : ℂ}, ‖u‖ = 1 → 1 / 6 < inner ℝ u z → (t, z) ∈ ringLens u := fun hu h2 =>
    (mem_ringLens_iff hu).2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  have hsq : ∀ {r : ℝ}, 1 / 36 < r ^ 2 → 1 / 6 < r ∨ r < -(1 / 6) := fun {r} hr => by
    rcases le_or_gt 0 r with h3 | h3
    · exact .inl (by nlinarith)
    · exact .inr (by nlinarith)
  rcases le_total (z.im ^ 2) (z.re ^ 2) with h2 | h2
  · rcases hsq (r := z.re) (by linarith) with h3 | h3
    · exact .inl ⟨key isUnitDirection_one.1 (by simpa [inner_eq_re_add_im] using h3), h3⟩
    · exact .inr (.inl ⟨key isUnitDirection_neg_one.1
        (by simp; linarith), h3⟩)
  · rcases hsq (r := z.im) (by linarith) with h3 | h3
    · exact .inr (.inr (.inl
        ⟨key isUnitDirection_I.1 (by simpa [inner_eq_re_add_im] using h3), h3⟩))
    · exact .inr (.inr (.inr ⟨key isUnitDirection_neg_I.1
        (by simp; linarith), h3⟩))

/-- Whole numbers which carry one small interval into another one. -/
theorem int_eq_of_add_mem {r a b : ℝ} {k c : ℤ} (h : r + k ∈ Ioo a b) (h1 : b - r < c + 1)
    (h2 : c - 1 < a - r) : k = c := by
  have h3 : (k : ℝ) < c + 1 := by linarith [h.2]
  have h4 : (c : ℝ) - 1 < k := by linarith [h.1]
  have h5 : k < c + 1 := by exact_mod_cast h3
  have h6 : c - 1 < k := by exact_mod_cast h4
  omega

theorem int_eq_zero_or_one {r a b : ℝ} {k : ℤ} (h : r + k ∈ Ioo a b) (h1 : b - r < 2)
    (h2 : -1 < a - r) : k = 0 ∨ k = 1 := by
  have h3 : (k : ℝ) < 2 := by linarith [h.2]
  have h4 : (-1 : ℝ) < k := by linarith [h.1]
  have h5 : k < 2 := by exact_mod_cast h3
  have h6 : -1 < k := by exact_mod_cast h4
  omega

/-- Points of the cells of both sheets in the ring. -/
theorem normSq_mem_of_mem_sheetCell {w : ℝ × ℂ} {m n : ℤ}
    (hx : w + latticeVector 0 m n ∈ sheetCell) : 1 / 18 < Complex.normSq w.2 := by
  obtain ⟨i, j, -, -, -, hx⟩ := hx
  have h := hx m n
  rwa [Prod.snd_add, latticeVector, add_sub_cancel_right] at h

namespace IsNeckTransport

variable {σ : ℤˣ} {p : ℍ[ℝ]} {ε : ℝ} {E E' : ℝ × ℂ → ℍ[ℝ]} {U V A J T : ℍ[ℝ]} {w : ℝ × ℂ}
  {m n m' n' : ℤ} (h : IsNeckTransport p ε E E' U V A J T)
include h

theorem dist_up_vertical (hw : w ∈ coreVertical) (hw2 : ‖w‖ ≤ 2) (hr : |w.2.im| ≤ 3 / 10)
    (hn : n = 0 ∨ n = 1) : dist (E (w + latticeVector 0 0 n) *
      signWord σ U V J (w + latticeVector 0 0 n).2) (E w * signWord σ U V J w.2) ≤ 8 * ε := by
  have h0 := h.nonneg
  rcases hn with rfl | rfl
  · have e : latticeVector 0 0 0 = 0 := by simp [latticeVector, Complex.ext_iff]
    rw [e, add_zero, dist_self]
    positivity
  · have e : latticeVector 0 0 1 = (0, Complex.I) := by simp [latticeVector, Complex.ext_iff]
    rw [e]
    exact h.dist_up_add_I hw hw2 hr

theorem dist_up_horizontal (hw : w ∈ coreHorizontal) (hw2 : ‖w‖ ≤ 2) (hr : |w.2.re| ≤ 3 / 10)
    (hm : m = 0 ∨ m = 1) : dist (E (w + latticeVector 0 m 0) *
      signWord σ U V J (w + latticeVector 0 m 0).2) (E w * signWord σ U V J w.2) ≤ 8 * ε := by
  have h0 := h.nonneg
  rcases hm with rfl | rfl
  · have e : latticeVector 0 0 0 = 0 := by simp [latticeVector, Complex.ext_iff]
    rw [e, add_zero, dist_self]
    positivity
  · have e : latticeVector 0 1 0 = (0, 1) := by simp [latticeVector, Complex.ext_iff]
    rw [e]
    linarith [h.dist_up_add_one (σ := σ) hw hw2 hr]

theorem dist_low_vertical (hp : ‖p‖ = 1) (hw : w ∈ coreVertical) (hw2 : ‖w‖ ≤ 2)
    (hn : n = 0 ∨ n = 1) : dist (E' (w + latticeVector 0 0 n) *
      stepWord A 1 J (w + latticeVector 0 0 n).2)
        (p ^ n * (E' w * stepWord A 1 J w.2) * J ^ n) ≤ 4 * ε := by
  have h0 := h.nonneg
  rcases hn with rfl | rfl
  · have e : latticeVector 0 0 0 = 0 := by simp [latticeVector, Complex.ext_iff]
    rw [e, add_zero, zpow_zero, zpow_zero, one_mul, mul_one, dist_self]
    positivity
  · have e : latticeVector 0 0 1 = (0, Complex.I) := by simp [latticeVector, Complex.ext_iff]
    rw [e, zpow_one, zpow_one]
    exact h.dist_low_add_I hp hw hw2

theorem dist_low_horizontal (hw : w ∈ coreHorizontal) (hw2 : ‖w‖ ≤ 2) (hr : |w.2.re| ≤ 3 / 10)
    (hm : m = 0 ∨ m = 1) : dist (E' (w + latticeVector 0 m 0) *
      stepWord A 1 J (w + latticeVector 0 m 0).2) (E' w * stepWord A 1 J w.2) ≤ 4 * ε := by
  have h0 := h.nonneg
  rcases hm with rfl | rfl
  · have e : latticeVector 0 0 0 = 0 := by simp [latticeVector, Complex.ext_iff]
    rw [e, add_zero, dist_self]
    positivity
  · have e : latticeVector 0 1 0 = (0, 1) := by simp [latticeVector, Complex.ext_iff]
    rw [e]
    linarith [h.dist_low_add_one hw hw2 hr]

/-- **The values at the same place of the ring** on the two sheets. -/
theorem dist_up_low (hp : ‖p‖ = 1) (hx : w + latticeVector 0 m n ∈ sheetCell)
    (hx' : ringMap w + latticeVector 0 m' n' ∈ sheetCell) : (n' = 0 ∨ n' = 1) ∧
    dist (E' (ringMap w + latticeVector 0 m' n') *
        stepWord A 1 J (ringMap w + latticeVector 0 m' n').2)
      (p ^ n' * (E (w + latticeVector 0 m n) * signWord σ U V J (w + latticeVector 0 m n).2) *
        J ^ n') ≤ 14 * ε := by
  have hz := normSq_mem_of_mem_sheetCell hx
  have hz' := normSq_mem_of_mem_sheetCell hx'
  have hzz : Complex.normSq w.2 < 18 / 256 := by
    have h0 : 0 < Complex.normSq w.2 := by linarith
    have h1 : Complex.normSq (ringMap w).2 = (16 * Complex.normSq w.2)⁻¹ ^ 2 * Complex.normSq w.2 :=
      normSq_ringInversion
    have h2 : Complex.normSq (ringMap w).2 * Complex.normSq w.2 = 1 / 256 := by
      rw [h1]
      field_simp
      norm_num
    nlinarith
  have hzz' : Complex.normSq (ringMap w).2 < 18 / 256 := by
    have h0 : 0 < Complex.normSq w.2 := by linarith
    have h1 : Complex.normSq (ringMap w).2 = (16 * Complex.normSq w.2)⁻¹ ^ 2 * Complex.normSq w.2 :=
      normSq_ringInversion
    have h2 : Complex.normSq (ringMap w).2 * Complex.normSq w.2 = 1 / 256 := by
      rw [h1]
      field_simp
      norm_num
    nlinarith
  have hb : ∀ {z : ℂ}, Complex.normSq z < 18 / 256 → |z.re| ≤ 27 / 100 ∧ |z.im| ≤ 27 / 100 :=
    fun {z} hz => by
      rw [Complex.normSq_apply] at hz
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg z.im]) (by norm_num),
        abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg z.re]) (by norm_num)⟩
  obtain ⟨hr, hi⟩ := hb hzz
  obtain ⟨hr', hi'⟩ := hb hzz'
  obtain ⟨ht, hxr, hxi⟩ := mem_Ioo_of_mem_sheetCell hx
  obtain ⟨-, hxr', hxi'⟩ := mem_Ioo_of_mem_sheetCell hx'
  have ht1 : |w.1| ≤ 1 := by
    have h1 : (w + latticeVector 0 m n).1 = w.1 := by simp [latticeVector]
    rw [h1] at ht
    linarith
  have hw : ‖w‖ ≤ 1 := max_le ht1 (by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq]
    linarith)
  have hw' : ‖ringMap w‖ ≤ 1 := max_le ht1 (by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq]
    linarith)
  have hpJ : ∀ {k : ℤ} {X Y : ℍ[ℝ]}, dist (p ^ k * X * J ^ k) (p ^ k * Y * J ^ k) = dist X Y :=
    fun {k X Y} => by
      rw [dist_mul_right_of_norm (by rw [norm_zpow, h.norm_J, one_zpow]),
        dist_mul_left_of_norm (by rw [norm_zpow, hp, one_zpow])]
  have hn1 : ‖((0 : ℝ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have hn2 : ‖((0 : ℝ), Complex.I)‖ = 1 := by simp [Prod.norm_def]
  have e1 : (w + latticeVector 0 m n).2.re = w.2.re + m := rfl
  have e2 : (w + latticeVector 0 m n).2.im = w.2.im + n := rfl
  have e1' : (ringMap w + latticeVector 0 m' n').2.re = (ringMap w).2.re + m' := rfl
  have e2' : (ringMap w + latticeVector 0 m' n').2.im = (ringMap w).2.im + n' := rfl
  rw [e1] at hxr
  rw [e2] at hxi
  rw [e1'] at hxr'
  rw [e2'] at hxi'
  have hri : |w.2.re| ≤ 3 / 10 ∧ |w.2.im| ≤ 3 / 10 :=
    ⟨hr.trans (by norm_num), hi.trans (by norm_num)⟩
  have hr1 := abs_le.1 hr
  have hi1 := abs_le.1 hi
  have hr1' := abs_le.1 hr'
  have hi1' := abs_le.1 hi'
  rcases exists_mem_ringLens (t := w.1) hz hzz with ⟨hu, h1⟩ | ⟨hu, h1⟩ | ⟨hu, h1⟩ | ⟨hu, h1⟩
  · have hu' := inner_mem_Ioo_of_mem_ringLens isUnitDirection_one.1
      (ringMap_mem_ringLens isUnitDirection_one.1 hu)
    rw [inner_eq_re_add_im] at hu'
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero] at hu'
    have hm : m = 0 := int_eq_of_add_mem hxr (by push_cast; linarith) (by push_cast; linarith)
    have hm' : m' = 0 := int_eq_of_add_mem hxr' (by push_cast; linarith [hu'.1])
      (by push_cast; linarith)
    subst hm hm'
    have hn := int_eq_zero_or_one hxi (by linarith) (by linarith)
    have hn' := int_eq_zero_or_one hxi' (by linarith) (by linarith)
    have h2 := h.dist_up_vertical (σ := σ) (w := w) ⟨by linarith, by linarith⟩ (by linarith)
      (hi.trans (by norm_num)) hn
    have h3 := h.dist_low_vertical (w := ringMap w) hp ⟨hu'.1, by linarith⟩ (by linarith) hn'
    have h4 := h.dist_ring (σ := σ) (.inr hu) ht1 hri (by linarith)
    rw [← hpJ (k := n')] at h2 h4
    rw [dist_comm] at h2
    exact ⟨hn', (dist_triangle4 _ _ _ _).trans
      ((add_le_add (add_le_add h3 h4) h2).trans_eq (by ring))⟩
  · have hu' := ringMap_mem_ringLens isUnitDirection_neg_one.1 hu
    have hu1 := inner_mem_Ioo_of_mem_ringLens isUnitDirection_neg_one.1 hu'
    rw [inner_eq_re_add_im] at hu1
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_mul,
      add_zero, neg_one_mul] at hu1
    have hm : m = 1 := int_eq_of_add_mem hxr (by push_cast; linarith) (by push_cast; linarith)
    have hm' : m' = 1 := int_eq_of_add_mem hxr' (by push_cast; linarith)
      (by push_cast; linarith [hu1.1])
    subst hm hm'
    have hn := int_eq_zero_or_one hxi (by linarith) (by linarith)
    have hn' := int_eq_zero_or_one hxi' (by linarith) (by linarith)
    have e : ∀ k, latticeVector 0 1 k = (0, 1) + latticeVector 0 0 k := fun k => by
      simp [latticeVector, Complex.ext_iff]
    have h2 := h.dist_up_vertical (σ := σ) (w := w + (0, 1)) (ringLens_neg_one_add_one hu)
      ((norm_add_le _ _).trans (by rw [hn1]; linarith)) (by simpa using hi.trans (by norm_num)) hn
    have h3 := h.dist_low_vertical (w := ringMap w + (0, 1)) hp (ringLens_neg_one_add_one hu')
      ((norm_add_le _ _).trans (by rw [hn1]; linarith)) hn'
    have h4 := h.dist_ring_left (σ := σ) hu ht1 hri (hr'.trans (by norm_num))
    rw [← hpJ (k := n')] at h2 h4
    rw [dist_comm] at h2
    rw [e, e, ← add_assoc, ← add_assoc]
    exact ⟨hn', (dist_triangle4 _ _ _ _).trans
      ((add_le_add (add_le_add h3 h4) h2).trans_eq (by ring))⟩
  · have hu' := inner_mem_Ioo_of_mem_ringLens isUnitDirection_I.1
      (ringMap_mem_ringLens isUnitDirection_I.1 hu)
    rw [inner_eq_re_add_im] at hu'
    simp only [Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add] at hu'
    have hn : n = 0 := int_eq_of_add_mem hxi (by push_cast; linarith) (by push_cast; linarith)
    have hn' : n' = 0 := int_eq_of_add_mem hxi' (by push_cast; linarith [hu'.1])
      (by push_cast; linarith)
    subst hn hn'
    have hm := int_eq_zero_or_one hxr (by linarith) (by linarith)
    have hm' := int_eq_zero_or_one hxr' (by linarith) (by linarith)
    have h2 := h.dist_up_horizontal (σ := σ) (w := w) ⟨by linarith, by linarith⟩ (by linarith)
      (hr.trans (by norm_num)) hm
    have h3 := h.dist_low_horizontal (w := ringMap w) ⟨hu'.1, by linarith⟩ (by linarith)
      (hr'.trans (by norm_num)) hm'
    have h4 := h.dist_ring (σ := σ) (.inl hu) ht1 hri (by linarith)
    rw [zpow_zero, zpow_zero, one_mul, mul_one]
    rw [dist_comm] at h2
    exact ⟨.inl rfl, (dist_triangle4 _ _ _ _).trans
      ((add_le_add (add_le_add h3 h4) h2).trans_eq (by ring))⟩
  · have hu' := ringMap_mem_ringLens isUnitDirection_neg_I.1 hu
    have hu1 := inner_mem_Ioo_of_mem_ringLens isUnitDirection_neg_I.1 hu'
    rw [inner_eq_re_add_im] at hu1
    simp only [Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, neg_zero, zero_mul,
      zero_add, neg_one_mul] at hu1
    have hn : n = 1 := int_eq_of_add_mem hxi (by push_cast; linarith) (by push_cast; linarith)
    have hn' : n' = 1 := int_eq_of_add_mem hxi' (by push_cast; linarith)
      (by push_cast; linarith [hu1.1])
    subst hn hn'
    have hm := int_eq_zero_or_one hxr (by linarith) (by linarith)
    have hm' := int_eq_zero_or_one hxr' (by linarith) (by linarith)
    have e : ∀ k, latticeVector 0 k 1 = (0, Complex.I) + latticeVector 0 k 0 := fun k => by
      simp [latticeVector, Complex.ext_iff]
    have h2 := h.dist_up_horizontal (σ := σ) (w := w + (0, Complex.I)) (ringLens_neg_I_add_I hu)
      ((norm_add_le _ _).trans (by rw [hn2]; linarith)) (by simpa using hr.trans (by norm_num)) hm
    have h3 := h.dist_low_horizontal (w := ringMap w + (0, Complex.I)) (ringLens_neg_I_add_I hu')
      ((norm_add_le _ _).trans (by rw [hn2]; linarith)) (by simpa using hr'.trans (by norm_num)) hm'
    have h4 := h.dist_ring_bottom (σ := σ) hu ht1 hri (by linarith)
    rw [← hpJ (k := 1)] at h2
    rw [dist_comm] at h2
    rw [e, e, ← add_assoc, ← add_assoc]
    rw [zpow_one, zpow_one] at h2 ⊢
    exact ⟨.inr rfl, (dist_triangle4 _ _ _ _).trans
      ((add_le_add (add_le_add h3 h4) h2).trans_eq (by ring))⟩

end IsNeckTransport

end FurtherProofs.PropertyP
