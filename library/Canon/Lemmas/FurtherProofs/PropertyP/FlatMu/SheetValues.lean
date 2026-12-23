/-
The values of the section of a neck on the two sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckRelations
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.StepWord

/-!
# Values on the sheets

The section of a neck is a sum of transports.  On the upper sheet it is the transport from the base
point times a combination of words in the holonomies, whose coefficients are smooth steps in the
coordinates.  On the lower sheet one of the holonomies is left out.  If the connection is nearly
flat, then the values at two points in the same place of a sheet are nearly the same.

## Main definition

* `FurtherProofs.PropertyP.sheetCell`: the part of a sheet in which the section is defined.

## Main results

* `FurtherProofs.PropertyP.IsNeckTransport.dist_up_lattice`: the upper sheet.
* `FurtherProofs.PropertyP.IsNeckTransport.dist_low_lattice`: the lower sheet.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

namespace IsNeckTransport

variable {σ : ℤˣ} {p : ℍ[ℝ]} {ε : ℝ} {E E' : ℝ × ℂ → ℍ[ℝ]} {U V A J T : ℍ[ℝ]} {x : ℝ × ℂ}
  (h : IsNeckTransport p ε E E' U V A J T)
include h

/-- Values with nearly the same transport. -/
theorem dist_mul_word_le {c : ℝ} {X Y W : ℍ[ℝ]} (hW : ‖W‖ ≤ c) (hXY : ‖X - Y‖ ≤ ε) :
    dist (X * W) (Y * W) ≤ c * ε := by
  rw [dist_eq_norm, ← sub_mul, norm_mul]
  exact (mul_le_mul hXY hW (norm_nonneg _) ((norm_nonneg _).trans h.U_V)).trans_eq (by ring)

theorem dist_up_add_one (hx : x ∈ coreHorizontal) (hx2 : ‖x‖ ≤ 2) (hr : |x.2.re| ≤ 3 / 10) :
    dist (E (x + (0, 1)) * signWord σ U V J (x + (0, 1)).2) (E x * signWord σ U V J x.2) ≤
      4 * ε := by
  rw [Prod.snd_add, signWord_add_one hr, ← mul_assoc]
  exact h.dist_mul_word_le (norm_signWord_le h.norm_U h.norm_V h.norm_J) (h.up_one hx hx2)

theorem dist_low_add_one (hx : x ∈ coreHorizontal) (hx2 : ‖x‖ ≤ 2) (hr : |x.2.re| ≤ 3 / 10) :
    dist (E' (x + (0, 1)) * stepWord A 1 J (x + (0, 1)).2) (E' x * stepWord A 1 J x.2) ≤ 2 * ε := by
  rw [Prod.snd_add, stepWord_add_one hr, ← mul_assoc]
  exact h.dist_mul_word_le (norm_stepWord_le h.norm_A norm_one h.norm_J) (h.low_one hx hx2)

theorem dist_up_add_I (hx : x ∈ coreVertical) (hx2 : ‖x‖ ≤ 2) (hr : |x.2.im| ≤ 3 / 10) :
    dist (E (x + (0, Complex.I)) * signWord σ U V J (x + (0, Complex.I)).2)
      (E x * signWord σ U V J x.2) ≤ 8 * ε := by
  have h1 := dist_signWord_add_I (σ := σ) hr h.norm_J h.U_V
  rw [← dist_mul_left_of_norm (a := E (x + (0, Complex.I)))
    (h.norm_up (.inr (by simpa [coreVertical] using hx)))] at h1
  have h2 := h.dist_mul_word_le
    (norm_signWord_le (σ := σ) (z := x.2) h.norm_U h.norm_V h.norm_J) (h.up_I hx hx2)
  rw [mul_assoc] at h2
  exact (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem dist_low_add_I (hp : ‖p‖ = 1) (hx : x ∈ coreVertical) (hx2 : ‖x‖ ≤ 2) :
    dist (E' (x + (0, Complex.I)) * stepWord A 1 J (x + (0, Complex.I)).2)
      (p * (E' x * stepWord A 1 J x.2) * J) ≤ 4 * ε := by
  rw [Prod.snd_add, stepWord_one_add_I]
  have h1 := norm_mul_stepWord_one_sub_le (z := x.2) h.norm_J h.A_J
  rw [← dist_eq_norm, ← dist_mul_left_of_norm (a := p * E' x)
    (by rw [norm_mul, hp, h.norm_low (.inr hx), one_mul])] at h1
  have h2 := h.dist_mul_word_le
    (norm_stepWord_le (z := x.2) h.norm_A norm_one h.norm_J) (h.low_I hx hx2)
  simp only [mul_assoc] at h1 h2 ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add h2 h1).trans_eq (by ring))

/-- The upper and the right part of the ring. -/
theorem dist_ring (hx : x ∈ ringLens Complex.I ∪ ringLens 1) (hx1 : |x.1| ≤ 1)
    (hr : |x.2.re| ≤ 3 / 10 ∧ |x.2.im| ≤ 3 / 10) (hr' : (ringMap x).2.re ≤ 3 / 10) :
    dist (E' (ringMap x) * stepWord A 1 J (ringMap x).2) (E x * signWord σ U V J x.2) ≤ 2 * ε := by
  have h1 : signWord σ U V J x.2 = 1 + J := signWord_of_abs_le hr.1 hr.2
  have h2 : stepWord A 1 J (ringMap x).2 = 1 + J := by
    simp [stepWord, stepTo_of_le hr', stepTo_one]
  rw [h1, h2, dist_comm]
  refine h.dist_mul_word_le ((norm_add_le _ _).trans ?_) (h.ring hx hx1)
  rw [norm_one, h.norm_J]
  norm_num

/-- The left part of the ring. -/
theorem dist_ring_left (hx : x ∈ ringLens (-1)) (hx1 : |x.1| ≤ 1)
    (hr : |x.2.re| ≤ 3 / 10 ∧ |x.2.im| ≤ 3 / 10) (hr' : |(ringMap x).2.re| ≤ 3 / 10) :
    dist (E' (ringMap x + (0, 1)) * stepWord A 1 J (ringMap x + (0, 1)).2)
      (E (x + (0, 1)) * signWord σ U V J (x + (0, 1)).2) ≤ 2 * ε := by
  have h1 : signWord σ U V J x.2 = 1 + J := signWord_of_abs_le hr.1 hr.2
  have h2 : stepWord A 1 J (ringMap x).2 = 1 + J := by
    simp [stepWord, stepTo_of_le (abs_le.1 hr').2, stepTo_one]
  rw [Prod.snd_add, Prod.snd_add, signWord_add_one hr.1, stepWord_add_one hr', h1, h2, dist_comm,
    ← mul_assoc, ← mul_assoc]
  refine h.dist_mul_word_le ((norm_add_le _ _).trans ?_) (h.ring_left hx hx1)
  rw [norm_one, h.norm_J]
  norm_num

/-- The lower part of the ring. -/
theorem dist_ring_bottom (hx : x ∈ ringLens (-Complex.I)) (hx1 : |x.1| ≤ 1)
    (hr : |x.2.re| ≤ 3 / 10 ∧ |x.2.im| ≤ 3 / 10) (hr' : (ringMap x).2.re ≤ 3 / 10) :
    dist (E' (ringMap x + (0, Complex.I)) * stepWord A 1 J (ringMap x + (0, Complex.I)).2)
      (p * (E (x + (0, Complex.I)) * signWord σ U V J (x + (0, Complex.I)).2) * J) ≤ 2 * ε := by
  have h1 : signWord σ U V J (x + (0, Complex.I)).2 = V * (1 + J) :=
    signWord_add_I_of_abs_le hr.1 hr.2
  have h2 : stepWord A 1 J (ringMap x).2 = 1 + J := by
    simp [stepWord, stepTo_of_le hr', stepTo_one]
  have h3 : p * (E (x + (0, Complex.I)) * (V * (1 + J))) * J =
      p * (E (x + (0, Complex.I)) * V) * J * (1 + J) := by noncomm_ring
  rw [h1, h3, Prod.snd_add, stepWord_one_add_I, h2, dist_comm]
  refine h.dist_mul_word_le ((norm_add_le _ _).trans ?_) (h.ring_bottom hx hx1)
  rw [norm_one, h.norm_J]
  norm_num

end IsNeckTransport

/-- The pieces of a sheet together. -/
def sheetCell : Set (ℝ × ℂ) := {x | ∃ i j, x ∈ sheetPiece i j}

section Cell

variable {x x' : ℝ × ℂ} {l m n : ℤ}

theorem sheetCell_subset : sheetCell ⊆ coreHorizontal ∪ coreVertical :=
  fun _ ⟨i, j, hx⟩ => sheetPiece_subset i j hx

theorem mem_Ioo_of_mem_sheetCell (hx : x ∈ sheetCell) :
    |x.1| < 1 / 10 ∧ x.2.re ∈ Ioo (-1 / 10 : ℝ) (11 / 10) ∧
      x.2.im ∈ Ioo (-1 / 10 : ℝ) (11 / 10) := by
  obtain ⟨i, j, hx⟩ := hx
  exact ⟨hx.1, pieceInterval_subset i hx.2.1, pieceInterval_subset j hx.2.2.1⟩

theorem norm_le_of_mem_sheetCell (hx : x ∈ sheetCell) : ‖x‖ ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := mem_Ioo_of_mem_sheetCell hx
  refine max_le (by rw [Real.norm_eq_abs]; linarith) ?_
  have h4 := abs_lt.2 ⟨by linarith [h2.1], h2.2⟩
  have h5 := abs_lt.2 ⟨by linarith [h3.1], h3.2⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith [abs_nonneg x.2.re, abs_nonneg x.2.im, sq_abs x.2.re, sq_abs x.2.im]

/-- Points of the cell in the same place of the sheet. -/
theorem sheetCell_cases (hx : x ∈ sheetCell) (hx' : x' ∈ sheetCell)
    (h : x' = x + latticeVector l m n) :
    l = 0 ∧ ((m = 0 ∧ n = 0) ∨
      (n = 0 ∧ ((m = 1 ∧ x ∈ coreHorizontal ∧ |x.2.re| ≤ 3 / 10) ∨
        (m = -1 ∧ x' ∈ coreHorizontal ∧ |x'.2.re| ≤ 3 / 10))) ∨
      (m = 0 ∧ ((n = 1 ∧ x ∈ coreVertical ∧ |x.2.im| ≤ 3 / 10) ∨
        (n = -1 ∧ x' ∈ coreVertical ∧ |x'.2.im| ≤ 3 / 10)))) := by
  have hV : ∀ {y : ℝ × ℂ}, y ∈ sheetCell → y.2.re < 1 / 10 ∨ 9 / 10 < y.2.re →
      y ∈ coreHorizontal := fun hy h => (sheetCell_subset hy).resolve_right fun h' =>
        h.elim (fun h => by linarith [h'.1]) fun h => by linarith [h'.2]
  have hH : ∀ {y : ℝ × ℂ}, y ∈ sheetCell → y.2.im < 1 / 10 ∨ 9 / 10 < y.2.im →
      y ∈ coreVertical := fun hy h => (sheetCell_subset hy).resolve_left fun h' =>
        h.elim (fun h => by linarith [h'.1]) fun h => by linarith [h'.2]
  obtain ⟨ht, hr, hi⟩ := mem_Ioo_of_mem_sheetCell hx
  obtain ⟨ht', hr', hi'⟩ := mem_Ioo_of_mem_sheetCell hx'
  have e1 : x'.1 = x.1 + l := by rw [h]; rfl
  have e2 : x'.2.re = x.2.re + m := by rw [h]; rfl
  have e3 : x'.2.im = x.2.im + n := by rw [h]; rfl
  have key : ∀ {k : ℤ}, |(k : ℝ)| < 2 → k = 0 ∨ k = 1 ∨ k = -1 := fun {k} hk => by
    have : |k| < 2 := by exact_mod_cast hk
    rw [abs_lt] at this
    omega
  have hl : l = 0 := by
    have h1 : |(l : ℝ)| < 1 := by
      rw [show (l : ℝ) = x'.1 - x.1 by linarith]
      exact (abs_sub _ _).trans_lt (by linarith)
    have h2 : |l| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h2
  have hm : |(m : ℝ)| < 2 := abs_lt.2 ⟨by linarith [hr.2, hr'.1], by linarith [hr.1, hr'.2]⟩
  have hn : |(n : ℝ)| < 2 := abs_lt.2 ⟨by linarith [hi.2, hi'.1], by linarith [hi.1, hi'.2]⟩
  refine ⟨hl, ?_⟩
  have hn0 : x ∈ coreHorizontal → x' ∈ coreHorizontal → n = 0 := fun h1 h2 => by
    have h3 : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have h2 : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 h2
  rcases key hm with rfl | rfl | rfl
  · rcases key hn with rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · push_cast at e3
      exact .inr (.inr ⟨rfl, .inl ⟨rfl, hH hx (.inl (by linarith [hi'.2])),
        abs_le.2 ⟨by linarith [hi.1], by linarith [hi'.2]⟩⟩⟩)
    · push_cast at e3
      exact .inr (.inr ⟨rfl, .inr ⟨rfl, hH hx' (.inl (by linarith [hi.2])),
        abs_le.2 ⟨by linarith [hi'.1], by linarith [hi.2]⟩⟩⟩)
  · push_cast at e2
    have h1 := hV hx (.inl (by linarith [hr'.2]))
    exact .inr (.inl ⟨hn0 h1 (hV hx' (.inr (by linarith [hr.1]))), .inl ⟨rfl, h1,
      abs_le.2 ⟨by linarith [hr.1], by linarith [hr'.2]⟩⟩⟩)
  · push_cast at e2
    have h1 := hV hx' (.inl (by linarith [hr.2]))
    exact .inr (.inl ⟨hn0 (hV hx (.inr (by linarith [hr'.1]))) h1, .inr ⟨rfl, h1,
      abs_le.2 ⟨by linarith [hr'.1], by linarith [hr.2]⟩⟩⟩)

end Cell

namespace IsNeckTransport

variable {σ : ℤˣ} {p : ℍ[ℝ]} {ε : ℝ} {E E' : ℝ × ℂ → ℍ[ℝ]} {U V A J T : ℍ[ℝ]} {x x' : ℝ × ℂ}
  {l m n : ℤ} (h : IsNeckTransport p ε E E' U V A J T)
include h

theorem nonneg : 0 ≤ ε := (norm_nonneg _).trans h.U_V

/-- **The values at the same place of the upper sheet.** -/
theorem dist_up_lattice (hx : x ∈ sheetCell) (hx' : x' ∈ sheetCell)
    (e : x' = x + latticeVector l m n) :
    dist (E x' * signWord σ U V J x'.2) (E x * signWord σ U V J x.2) ≤ 8 * ε := by
  have h0 := h.nonneg
  have e1 : latticeVector 0 1 0 = (0, 1) := by simp [latticeVector, Complex.ext_iff]
  have e1' : latticeVector 0 (-1) 0 = -(0, 1) := by simp [latticeVector, Complex.ext_iff]
  have e2 : latticeVector 0 0 1 = (0, Complex.I) := by simp [latticeVector, Complex.ext_iff]
  have e2' : latticeVector 0 0 (-1) = -(0, Complex.I) := by simp [latticeVector, Complex.ext_iff]
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, ⟨rfl, hH, hr⟩ | ⟨rfl, hH, hr⟩⟩ | ⟨rfl, ⟨rfl, hV, hr⟩ |
    ⟨rfl, hV, hr⟩⟩⟩ := sheetCell_cases hx hx' e
  · have e0 : latticeVector 0 0 0 = 0 := by simp [latticeVector, Complex.ext_iff]
    rw [e, e0, add_zero, dist_self]
    positivity
  · rw [e, e1]
    linarith [h.dist_up_add_one (σ := σ) hH (norm_le_of_mem_sheetCell hx) hr]
  · rw [e1', ← sub_eq_add_neg, eq_sub_iff_add_eq] at e
    rw [← e, dist_comm]
    linarith [h.dist_up_add_one (σ := σ) hH (norm_le_of_mem_sheetCell hx') hr]
  · rw [e, e2]
    exact h.dist_up_add_I hV (norm_le_of_mem_sheetCell hx) hr
  · rw [e2', ← sub_eq_add_neg, eq_sub_iff_add_eq] at e
    rw [← e, dist_comm]
    exact h.dist_up_add_I hV (norm_le_of_mem_sheetCell hx') hr

/-- **The values at the same place of the lower sheet.** -/
theorem dist_low_lattice (hp : ‖p‖ = 1) (hx : x ∈ sheetCell) (hx' : x' ∈ sheetCell)
    (e : x' = x + latticeVector l m n) : dist (E' x' * stepWord A 1 J x'.2)
      (p ^ n * (E' x * stepWord A 1 J x.2) * J ^ n) ≤ 4 * ε := by
  have h0 := h.nonneg
  have e1 : latticeVector 0 1 0 = (0, 1) := by simp [latticeVector, Complex.ext_iff]
  have e1' : latticeVector 0 (-1) 0 = -(0, 1) := by simp [latticeVector, Complex.ext_iff]
  have e2 : latticeVector 0 0 1 = (0, Complex.I) := by simp [latticeVector, Complex.ext_iff]
  have e2' : latticeVector 0 0 (-1) = -(0, Complex.I) := by simp [latticeVector, Complex.ext_iff]
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, ⟨rfl, hH, hr⟩ | ⟨rfl, hH, hr⟩⟩ | ⟨rfl, ⟨rfl, hV, hr⟩ |
    ⟨rfl, hV, hr⟩⟩⟩ := sheetCell_cases hx hx' e
  · have e0 : latticeVector 0 0 0 = 0 := by simp [latticeVector, Complex.ext_iff]
    rw [e, e0, add_zero, zpow_zero, zpow_zero, one_mul, mul_one, dist_self]
    positivity
  · rw [e, e1, zpow_zero, zpow_zero, one_mul, mul_one]
    linarith [h.dist_low_add_one hH (norm_le_of_mem_sheetCell hx) hr]
  · rw [e1', ← sub_eq_add_neg, eq_sub_iff_add_eq] at e
    rw [← e, dist_comm, zpow_zero, zpow_zero, one_mul, mul_one]
    linarith [h.dist_low_add_one hH (norm_le_of_mem_sheetCell hx') hr]
  · rw [e, e2, zpow_one, zpow_one]
    exact h.dist_low_add_I hp hV (norm_le_of_mem_sheetCell hx)
  · rw [e2', ← sub_eq_add_neg, eq_sub_iff_add_eq] at e
    have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
    have hJ0 : J ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_J])
    rw [← e, dist_comm, zpow_neg_one, zpow_neg_one, ← dist_mul_left_of_norm hp,
      ← dist_mul_right_of_norm h.norm_J]
    simpa only [mul_assoc, mul_inv_cancel_left₀ hp0, inv_mul_cancel₀ hJ0, mul_one] using
      h.dist_low_add_I hp hV (norm_le_of_mem_sheetCell hx')

end IsNeckTransport

end FurtherProofs.PropertyP
