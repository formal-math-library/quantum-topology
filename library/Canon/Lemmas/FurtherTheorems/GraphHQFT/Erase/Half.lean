/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Graph

/-!
# The halves of the arcs of a graph without one coupon

When a coupon is erased, one half of the arc through its place is a half of an old arc.  The other
half runs along an old arc, straight through the coupon and along a half of the other old arc.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.half_erase_of_ne`: the other arcs.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.half_erase_false`, `half_erase_true`: the kept half.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.exists_half_erase_true`, `exists_half_erase_false`:
  the half through the coupon.
-/

open Set RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph.IsErasable

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e) {b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))}

theorem half_erase_of_ne (hb : h.old b false ≠ Γ.above D) (i : Bool) :
    h.erase.half b i = Γ.half (h.old b false) i := by
  have h₁ := h.old_true_of_ne hb
  have hr : b ∈ h.erase.cut ↔ h.old b false ∈ Γ.cut := by
    change _ ∨ _ ↔ _
    rw [h₁, or_self]
  have hi : h.old b i = h.old b false := by cases i; exacts [rfl, h₁]
  have ha : h.erase.arc b i = Γ.arc (h.old b false) i := (h.restArc_of_ne hb).trans (by rw [hi])
  funext p
  by_cases hc : b ∈ h.erase.cut
  · rw [h.erase.half_of_mem hc, Γ.half_of_mem (hr.1 hc), ha]
  · rw [h.erase.half_of_notMem hc, Γ.half_of_notMem (mt hr.2 hc), ha]

/-- The spliced arc below the coupon `D`. -/
theorem spliced_of_le_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ column)
    (ht : spliceHeight (Γ.place D e) p.2.1 ≤ 0) : h.spliced p =
      Γ.arc (Γ.first D) false (lift (fun t => 1 + spliceHeight (Γ.place D e) t / 3) p) := by
  rw [h.spliced_eq hp, threeBoxes, if_neg (by simp only [lift]; linarith)]
  split_ifs with h₀
  · obtain ⟨δ, hδ, H⟩ := Γ.arc_start (Γ.first D)
    have ht := le_antisymm ht h₀
    have := H p.1 hp.1 p.2.2 hp.2.2 0 (by simpa using hδ)
    rw [add_zero, mul_zero] at this
    simp only [lift] at ht ⊢
    rw [ht, zero_div, add_zero, this]
    rfl
  · rfl

/-- The spliced arc in the coupon `D`. -/
theorem spliced_of_mem_Icc {p : ℝ × ℝ × ℝ} (hp : p ∈ column)
    (ht : spliceHeight (Γ.place D e) p.2.1 ∈ Icc (0 : ℝ) 1) :
    h.spliced p = Γ.port (Γ.first D) (lift (spliceHeight (Γ.place D e)) p) := by
  rw [h.spliced_eq hp, threeBoxes]
  split_ifs with h₁ h₀
  · have H := Γ.arc_end (Γ.above D)
    rw [Γ.perm_above] at H
    obtain ⟨δ, hδ, H⟩ := H
    have ht := le_antisymm ht.2 h₁
    have := H p.1 hp.1 p.2.2 hp.2.2 0 (by simpa using hδ)
    rw [mul_zero, add_zero] at this
    simp only [lift] at ht ⊢
    rw [ht, sub_self, zero_div, this]
    rfl
  · rfl
  · exact (h₀ ht.1).elim

/-- The spliced arc above the coupon `D`. -/
theorem spliced_of_one_le {p : ℝ × ℝ × ℝ} (hp : p ∈ column)
    (ht : 1 ≤ spliceHeight (Γ.place D e) p.2.1) : h.spliced p =
      Γ.arc (Γ.above D) true (lift (fun t => (spliceHeight (Γ.place D e) t - 1) / 3) p) := by
  rw [h.spliced_eq hp, threeBoxes, if_pos (by exact ht)]
  rfl

/-- The height on a spliced arc in terms of that on its half `i`. -/
def halfHeight (m : Option Bool) (i : Bool) (t : ℝ) : ℝ :=
  if m = none then cond i (2 * t) (2 * t - 1) else t

theorem continuous_halfHeight (m : Option Bool) (i : Bool) : Continuous (halfHeight m i) := by
  unfold halfHeight
  split_ifs
  · cases i <;> simp only [cond_true, cond_false] <;> fun_prop
  · fun_prop

theorem strictMono_halfHeight (m : Option Bool) (i : Bool) : StrictMono (halfHeight m i) := by
  intro t t' h
  unfold halfHeight
  split_ifs
  · cases i <;> simp only [cond_true, cond_false] <;> linarith
  · exact h

theorem half_erase_eq_spliced (hb : h.old b false = Γ.above D) (p : ℝ × ℝ × ℝ) :
    h.erase.half b (!e) p = h.spliced (lift (halfHeight (Γ.place D e) (!e)) p) := by
  have h₁ := h.old_true_of_eq hb
  have hi : h.old b (!e) ∉ Γ.cut := by
    have hn := h.notMem_cut
    cases e
    exacts [h₁ ▸ hn, hb ▸ hn]
  have ha : h.erase.arc b (!e) = h.spliced := h.restArc_of_mem hb hi
  have hr : b ∈ h.erase.cut ↔ Γ.place D e = none := by
    change _ ∨ _ ↔ _
    rw [h₁, hb, place]
    split_ifs with hc <;> simp [hc]
  by_cases hc : b ∈ h.erase.cut
  · rw [h.erase.half_of_mem hc, ha]
    exact congrArg h.spliced (Prod.ext rfl (Prod.ext (if_pos (hr.1 hc)).symm rfl))
  · rw [h.erase.half_of_notMem hc, ha]
    exact congrArg h.spliced (Prod.ext rfl (Prod.ext (if_neg (mt hr.2 hc)).symm rfl))

/-- The half at the start of the joined arc, if the coupon goes to its end. -/
theorem half_erase_false (h : Γ.IsErasable D false) (hb : h.old b false = Γ.above D)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ column) (ht : 1 / 2 ≤ p.2.1) :
    h.erase.half b false p = Γ.half (Γ.above D) false p := by
  have h₁ := h.old_true_of_eq hb
  have hn : Γ.first D ∉ Γ.cut := h.notMem_cut
  by_cases hc : Γ.above D ∈ Γ.cut
  · rw [h.erase.half_of_mem (.inl (hb ▸ hc)), Γ.half_of_mem hc]
    exact congrFun ((h.restArc_of_mem_cut (hb ▸ hc)).trans (by rw [hb])) _
  · have hr : b ∉ h.erase.cut := not_or.2 ⟨hb ▸ hc, h₁ ▸ hn⟩
    have hm : Γ.place D false = some false := if_neg (not_or.2 ⟨hc, hn⟩)
    have hH := spliceHeight_of_ge (m := Γ.place D false) (t := p.2.1) (by
      rw [hm]
      norm_num [spliceEnd]
      linarith)
    rw [h.erase.half_of_notMem hr, Γ.half_of_notMem hc, Γ.arc_eq _ hc]
    refine (congrFun (h.restArc_of_mem hb (hb ▸ hc)) p).trans ?_
    rw [h.spliced_of_one_le hp (by rw [hH]; linarith), lift, hH]
    exact congrArg _ (Prod.ext rfl (Prod.ext (by ring) rfl))

/-- The half at the end of the joined arc, if the coupon goes to its start. -/
theorem half_erase_true (h : Γ.IsErasable D true) (hb : h.old b false = Γ.above D)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ column) (ht : p.2.1 ≤ 1 / 2) :
    h.erase.half b true p = Γ.half (Γ.first D) true p := by
  have h₁ := h.old_true_of_eq hb
  have hn : Γ.above D ∉ Γ.cut := h.notMem_cut
  by_cases hc : Γ.first D ∈ Γ.cut
  · rw [h.erase.half_of_mem (.inr (h₁ ▸ hc)), Γ.half_of_mem hc]
    exact congrFun ((h.restArc_of_mem_cut (h₁ ▸ hc)).trans (by rw [h₁])) _
  · have hr : b ∉ h.erase.cut := not_or.2 ⟨hb ▸ hn, h₁ ▸ hc⟩
    have hm : Γ.place D true = some true := if_neg (not_or.2 ⟨hn, hc⟩)
    have hH := spliceHeight_of_le (m := Γ.place D true) (t := p.2.1) (by
      rw [hm]
      norm_num [spliceStart]
      linarith)
    rw [h.erase.half_of_notMem hr, Γ.half_of_notMem hc, ← Γ.arc_eq _ hc]
    refine (congrFun (h.restArc_of_mem hb (h₁ ▸ hc)) p).trans ?_
    rw [h.spliced_of_le_zero hp (by rw [hH]; linarith), lift, hH]
    exact congrArg _ (Prod.ext rfl (Prod.ext (by ring) rfl))

/-- The half at the end of the joined arc, if the coupon goes to its end: it runs along the arc
below the coupon, through the coupon and along half of the arc above it. -/
theorem exists_half_erase_true (h : Γ.IsErasable D false) (hb : h.old b false = Γ.above D) :
    ∃ α β : ℝ → ℝ, Continuous α ∧ StrictMono α ∧ α 0 = 0 ∧ α (1 / 6) = 1 ∧
      Continuous β ∧ StrictMono β ∧ β (1 / 3) = 0 ∧ β (1 / 2) = 1 / 2 ∧
      ∀ p ∈ column, (p.2.1 ≤ 1 / 6 → h.erase.half b true p = Γ.arc (Γ.first D) false (lift α p)) ∧
        (p.2.1 ∈ Icc (1 / 6) (1 / 3) →
          h.erase.half b true p = Γ.port (Γ.first D) (lift (6 * · - 1) p)) ∧
        (1 / 3 ≤ p.2.1 → h.erase.half b true p = Γ.half (Γ.above D) true (lift β p)) := by
  set m := Γ.place D false
  set σ := halfHeight m true
  have hn : Γ.first D ∉ Γ.cut := h.notMem_cut
  have hm : m = none ↔ Γ.above D ∈ Γ.cut := by
    simp only [m, place]
    split_ifs with hc <;> simp_all
  have hm' : m ≠ none → m = some false := fun hc => by
    simp only [m, place] at hc ⊢
    split_ifs with hc' <;> simp_all
  have hσ : Continuous σ := continuous_halfHeight m true
  have hσ' : StrictMono σ := strictMono_halfHeight m true
  have hH := (contDiff_spliceHeight m).continuous
  have hH' := (strictMono_spliceHeight m).comp hσ'
  have h₀ : spliceHeight m (σ 0) = -3 := by
    rw [show σ 0 = 0 by simp [σ, halfHeight], spliceHeight_zero]
  have h₁ : ∀ t ∈ Icc (1 / 6 : ℝ) (1 / 3), spliceHeight m (σ t) = 6 * t - 1 := fun t ht => by
    by_cases hc : m = none
    · simp only [σ, halfHeight, hc, if_true, cond_true]
      rw [spliceHeight_of_mem (by norm_num [spliceStart, spliceEnd]; constructor <;>
        linarith [ht.1, ht.2])]
      norm_num [spliceStart, spliceEnd]
      ring
    · simp only [σ, halfHeight, hc, if_false]
      rw [hm' hc, spliceHeight_of_mem (by simpa [spliceStart, spliceEnd] using ht)]
      norm_num [spliceStart, spliceEnd]
      ring
  have h₂ : spliceHeight m (σ (1 / 2)) = if m = none then 4 else 5 / 2 := by
    split_ifs with hc
    · rw [show σ (1 / 2) = 1 by simp [σ, halfHeight, hc], spliceHeight_one]
    · rw [show σ (1 / 2) = 1 / 2 by simp [σ, halfHeight, hc], hm' hc,
        spliceHeight_of_ge (by norm_num [spliceEnd])]
      norm_num
  have h₃ := h₁ (1 / 6) (by norm_num)
  have h₄ := h₁ (1 / 3) (by norm_num)
  have hc₀ : (0 : ℝ) < if m = none then 6 else 3 := by split_ifs <;> norm_num
  have hs : ∀ p, h.erase.half b true p = h.spliced (lift σ p) := h.half_erase_eq_spliced hb
  refine ⟨fun t => 1 + spliceHeight m (σ t) / 3, fun t => (spliceHeight m (σ t) - 1) /
    if m = none then 6 else 3, by fun_prop, fun t t' ht => ?_, by simp only [h₀]; norm_num,
    by simp only [h₃]; norm_num, by fun_prop, fun t t' ht => ?_, by simp only [h₄]; norm_num,
    by simp only [h₂]; split_ifs <;> norm_num,
    fun p hp => ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩⟩
  · have := hH' ht
    simp only [Function.comp_apply] at this ⊢
    linarith
  · have := hH' ht
    simp only [Function.comp_apply] at this ⊢
    gcongr
  · have := hH'.monotone ht
    simp only [Function.comp_apply] at this
    rw [hs]
    exact h.spliced_of_le_zero ⟨hp.1, trivial, hp.2.2⟩ (by
      simp only [lift]
      linarith)
  · rw [hs]
    refine (h.spliced_of_mem_Icc (p := lift σ p) ⟨hp.1, trivial, hp.2.2⟩ ?_).trans
      (congrArg _ (Prod.ext rfl (Prod.ext (h₁ _ ht) rfl)))
    exact (h₁ _ ht).symm ▸ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have := hH'.monotone ht
    simp only [Function.comp_apply] at this
    rw [hs]
    refine (h.spliced_of_one_le (p := lift σ p) ⟨hp.1, trivial, hp.2.2⟩ (by
      simp only [lift]
      linarith)).trans ?_
    by_cases hc : Γ.above D ∈ Γ.cut
    · rw [Γ.half_of_mem hc]
      refine congrArg _ (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [lift, if_pos (hm.2 hc), cond_true]
      ring
    · rw [Γ.half_of_notMem hc]
      refine congrArg _ (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [lift, if_neg (mt hm.1 hc)]
      rfl

/-- The half at the start of the joined arc, if the coupon goes to its start: it runs along half of
the arc below the coupon, through the coupon and along the arc above it. -/
theorem exists_half_erase_false (h : Γ.IsErasable D true) (hb : h.old b false = Γ.above D) :
    ∃ α β : ℝ → ℝ, Continuous α ∧ StrictMono α ∧ α (5 / 6) = 0 ∧ α 1 = 1 ∧
      Continuous β ∧ StrictMono β ∧ β (1 / 2) = 1 / 2 ∧ β (2 / 3) = 1 ∧
      ∀ p ∈ column, (5 / 6 ≤ p.2.1 → h.erase.half b false p = Γ.arc (Γ.above D) true (lift α p)) ∧
        (p.2.1 ∈ Icc (2 / 3) (5 / 6) →
          h.erase.half b false p = Γ.port (Γ.first D) (lift (6 * · - 4) p)) ∧
        (p.2.1 ≤ 2 / 3 → h.erase.half b false p = Γ.half (Γ.first D) false (lift β p)) := by
  set m := Γ.place D true
  set σ := halfHeight m false
  have hn : Γ.above D ∉ Γ.cut := h.notMem_cut
  have hm : m = none ↔ Γ.first D ∈ Γ.cut := by
    simp only [m, place]
    split_ifs with hc <;> simp_all
  have hm' : m ≠ none → m = some true := fun hc => by
    simp only [m, place] at hc ⊢
    split_ifs with hc' <;> simp_all
  have hσ : Continuous σ := continuous_halfHeight m false
  have hH := (contDiff_spliceHeight m).continuous
  have hH' := (strictMono_spliceHeight m).comp (strictMono_halfHeight m false)
  have h₀ : spliceHeight m (σ 1) = 4 := by
    rw [show σ 1 = 1 by norm_num [σ, halfHeight], spliceHeight_one]
  have h₁ : ∀ t ∈ Icc (2 / 3 : ℝ) (5 / 6), spliceHeight m (σ t) = 6 * t - 4 := fun t ht => by
    by_cases hc : m = none
    · simp only [σ, halfHeight, hc, if_true, cond_false]
      rw [spliceHeight_of_mem (by norm_num [spliceStart, spliceEnd]; constructor <;>
        linarith [ht.1, ht.2])]
      norm_num [spliceStart, spliceEnd]
      ring
    · simp only [σ, halfHeight, hc, if_false]
      rw [hm' hc, spliceHeight_of_mem (by simpa [spliceStart, spliceEnd] using ht)]
      norm_num [spliceStart, spliceEnd]
      ring
  have h₂ : spliceHeight m (σ (1 / 2)) = if m = none then -3 else -(3 / 2) := by
    split_ifs with hc
    · rw [show σ (1 / 2) = 0 by simp [σ, halfHeight, hc], spliceHeight_zero]
    · rw [show σ (1 / 2) = 1 / 2 by simp [σ, halfHeight, hc], hm' hc,
        spliceHeight_of_le (by norm_num [spliceStart])]
      norm_num
  have h₃ := h₁ (2 / 3) (by norm_num)
  have h₄ := h₁ (5 / 6) (by norm_num)
  have hc₀ : (0 : ℝ) < if m = none then 6 else 3 := by split_ifs <;> norm_num
  have hs : ∀ p, h.erase.half b false p = h.spliced (lift σ p) := h.half_erase_eq_spliced hb
  refine ⟨fun t => (spliceHeight m (σ t) - 1) / 3, fun t => 1 + spliceHeight m (σ t) /
    if m = none then 6 else 3, by fun_prop, fun t t' ht => ?_, by simp only [h₄]; norm_num,
    by simp only [h₀]; norm_num, by fun_prop, fun t t' ht => ?_,
    by simp only [h₂]; split_ifs <;> norm_num, by simp only [h₃]; norm_num,
    fun p hp => ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩⟩
  · have := hH' ht
    simp only [Function.comp_apply] at this ⊢
    linarith
  · have := hH' ht
    simp only [Function.comp_apply] at this ⊢
    gcongr
  · have := hH'.monotone ht
    simp only [Function.comp_apply] at this
    rw [hs]
    exact h.spliced_of_one_le (p := lift σ p) ⟨hp.1, trivial, hp.2.2⟩ (by
      simp only [lift]
      linarith)
  · rw [hs]
    refine (h.spliced_of_mem_Icc (p := lift σ p) ⟨hp.1, trivial, hp.2.2⟩ ?_).trans
      (congrArg _ (Prod.ext rfl (Prod.ext (h₁ _ ht) rfl)))
    exact (h₁ _ ht).symm ▸ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have := hH'.monotone ht
    simp only [Function.comp_apply] at this
    rw [hs]
    refine (h.spliced_of_le_zero (p := lift σ p) ⟨hp.1, trivial, hp.2.2⟩ (by
      simp only [lift]
      linarith)).trans ?_
    by_cases hc : Γ.first D ∈ Γ.cut
    · rw [Γ.half_of_mem hc]
      refine congrArg _ (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [lift, if_pos (hm.2 hc), cond_false]
      ring
    · rw [Γ.half_of_notMem hc]
      refine congrArg _ (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [lift, if_neg (mt hm.1 hc)]
      rfl

end FurtherTheorems.GraphHQFT.CutGraph.IsErasable

end
