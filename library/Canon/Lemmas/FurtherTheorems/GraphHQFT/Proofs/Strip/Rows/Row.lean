/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# Rows of triangles across a strip

Lines from the back of a strip to its front cut it into a row of triangles, between the middle of a
coupon and the middle of an arc.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Row`: the lines of a row.
* `FurtherTheory.GraphHQFT.RibbonGraph.Row.corner`: the corners of its triangles.
* `FurtherTheory.GraphHQFT.RibbonGraph.Row.face`: the triangles on a sheet.
* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap.rowFace`: the same, moved by a bijection of the
  strips.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Row.exists_corner_sum`: the triangles cover the strip.
* `FurtherTheory.GraphHQFT.RibbonGraph.Row.sum_eq_of_eq`: they meet in common faces only.
-/

open Set RibbonGraphB

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

/-- **The lines of a row of triangles**, from the middle of a coupon to the middle of an arc.  A
triangle lies between two lines, which differ at the end in front for the mark `true` and at the end
behind for the mark `false`. -/
structure Row {n : ℕ} (t : Fin n → Bool) where
  /-- The ends of the lines, behind (`false`) and in front (`true`). -/
  line : Fin (n + 1) → Bool → ℝ
  line_zero : ∀ z, line 0 z = 1
  line_last : ∀ z, line (Fin.last n) z = 0
  line_succ : ∀ i, line i.succ (!t i) = line i.castSucc (!t i)
  line_lt : ∀ i, line i.succ (t i) < line i.castSucc (t i)

theorem outward_false : outward false = -1 := by norm_num [outward]

theorem outward_true : outward true = 1 := by norm_num [outward]

namespace Row

variable {n : ℕ} {t : Fin n → Bool} (x : Row t)

/-- The corners of a triangle, where the lines before and after it end. -/
def corner (i : Fin n) : Fin 3 → ℝ × ℝ :=
  ![(x.line i.castSucc false, outward false), (x.line i.succ (t i), outward (t i)),
    (x.line i.castSucc true, outward true)]

section Order

variable {α : Type*} [LinearOrder α] {g : Fin (n + 1) → Bool → α}
  (hg : ∀ i, g i.succ (t i) < g i.castSucc (t i))
  (hg' : ∀ i, g i.succ (!t i) = g i.castSucc (!t i))

include hg hg'

omit x in
/-- Ends of lines that move in one sense only. -/
theorem antitone_of_lt (z : Bool) : Antitone fun i => g i z :=
  Fin.antitone_iff_succ_le.2 fun i => by
    by_cases h : z = t i
    · exact h ▸ (hg i).le
    · rw [Bool.eq_not.2 h]
      exact (hg' i).le

omit x in
/-- If an end has come back, then it has not moved. -/
theorem eq_of_eq {β : Type*} {f : Fin (n + 1) → Bool → β}
    (hf : ∀ i, f i.succ (!t i) = f i.castSucc (!t i)) {z : Bool} {i k : Fin (n + 1)} (h : i ≤ k)
    (he : g i z = g k z) : f i z = f k z := by
  induction k using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 h]
  | succ k ih =>
    rcases h.eq_or_lt with rfl | h
    · rfl
    have h' : i ≤ k.castSucc := Fin.le_castSucc_iff.2 h
    have h₁ : g k.castSucc z ≤ g i z := antitone_of_lt hg hg' z h'
    have h₂ : g k.succ z ≤ g k.castSucc z := antitone_of_lt hg hg' z k.castSucc_le_succ
    have hz : z ≠ t k := by
      rintro rfl
      exact ((hg k).trans_le h₁).ne' he
    rw [ih h' (le_antisymm (he.trans_le h₂) h₁), Bool.eq_not.2 hz, hf]

end Order

theorem antitone_line (z : Bool) : Antitone fun i => x.line i z :=
  antitone_of_lt x.line_lt x.line_succ z

theorem line_mem (i : Fin (n + 1)) (z : Bool) : x.line i z ∈ Icc (0 : ℝ) 1 :=
  ⟨x.line_last z ▸ x.antitone_line z (Fin.le_last i), x.line_zero z ▸ x.antitone_line z i.zero_le⟩

theorem corner_mem (i : Fin n) (j : Fin 3) : x.corner i j ∈ stripBox := by
  fin_cases j
  exacts [⟨x.line_mem _ _, outward_mem false⟩, ⟨x.line_mem _ _, outward_mem _⟩,
    ⟨x.line_mem _ _, outward_mem true⟩]

/-- The point of a triangle with given weights of the corners. -/
theorem sum_corner_mem (i : Fin n) (q : stdSimplex ℝ (Fin 3)) :
    ∑ j, q j • x.corner i j ∈ stripBox :=
  ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
    fun j _ => x.corner_mem i j

/-- The place where a line meets a line along the strip. -/
def height (i : Fin (n + 1)) (ζ : ℝ) : ℝ :=
  (1 - ζ) / 2 * x.line i false + (1 + ζ) / 2 * x.line i true

theorem antitone_height {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) : Antitone fun i => x.height i ζ :=
  fun i k h => add_le_add
    (mul_le_mul_of_nonneg_left (x.antitone_line false h) (by linarith [hζ.2]))
    (mul_le_mul_of_nonneg_left (x.antitone_line true h) (by linarith [hζ.1]))

include x in
theorem pos : 0 < n := by
  by_contra h
  obtain rfl : n = 0 := by omega
  exact zero_ne_one ((x.line_last true).symm.trans (x.line_zero true))

/-- **The triangles of a row cover the strip.** -/
theorem exists_corner_sum {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    ∃ i, ∃ q : stdSimplex ℝ (Fin 3), ∑ j, q j • x.corner i j = p := by
  obtain ⟨s, ζ⟩ := p
  obtain ⟨⟨hs₀, hs₁⟩, hζ₀, hζ₁⟩ := hp
  simp only at hs₀ hs₁ hζ₀ hζ₁
  obtain ⟨i, h₁, h₂⟩ : ∃ i : Fin n, x.height i.succ ζ ≤ s ∧ s ≤ x.height i.castSucc ζ := by
    by_contra! H
    have h : ∀ i : Fin (n + 1), s ≤ x.height i ζ := fun i => by
      induction i using Fin.induction with
      | zero =>
        refine hs₁.trans_eq ?_
        rw [height, x.line_zero, x.line_zero]
        ring
      | succ i ih =>
        by_contra! h
        exact (H i h.le).not_ge ih
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 x.pos
    refine (H (Fin.last m) ?_).not_ge (h _)
    rw [Fin.succ_last, height, x.line_last, x.line_last]
    linarith
  have key : ∀ q : Fin 3 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ∑ j, q j • x.corner i j = (s, ζ) →
      ∃ i, ∃ q : stdSimplex ℝ (Fin 3), ∑ j, q j • x.corner i j = (s, ζ) :=
    fun q h₀ h₁ h => ⟨i, ⟨q, h₀, h₁⟩, h⟩
  have hl := x.line_lt i
  have hs := x.line_succ i
  unfold height at h₁ h₂
  cases ht : t i <;> rw [ht] at hl hs <;> simp only [Bool.not_true, Bool.not_false] at hs <;>
    rw [hs] at h₁
  · set b := x.line i.castSucc false
    set b' := x.line i.succ false
    set f := x.line i.castSucc true
    have hb : 0 < b - b' := sub_pos.2 hl
    refine key ![(s - (1 + ζ) / 2 * f - (1 - ζ) / 2 * b') / (b - b'),
      ((1 - ζ) / 2 * b - (s - (1 + ζ) / 2 * f)) / (b - b'), (1 + ζ) / 2] (fun j => ?_) ?_ ?_
    · fin_cases j
      exacts [div_nonneg (by linarith) hb.le, div_nonneg (by linarith) hb.le,
        by show 0 ≤ (1 + ζ) / 2; linarith]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    · rw [Fin.sum_univ_three]
      refine Prod.ext ?_ ?_
      · simp only [corner, ht, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        change _ * b + _ * b' + _ * f = s
        field_simp
        ring
      · simp only [corner, ht, outward_false, outward_true, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp
        ring
  · set b := x.line i.castSucc false
    set f' := x.line i.succ true
    set f := x.line i.castSucc true
    have hb : 0 < f - f' := sub_pos.2 hl
    refine key ![(1 - ζ) / 2, ((1 + ζ) / 2 * f - (s - (1 - ζ) / 2 * b)) / (f - f'),
      (s - (1 - ζ) / 2 * b - (1 + ζ) / 2 * f') / (f - f')] (fun j => ?_) ?_ ?_
    · fin_cases j
      exacts [by show 0 ≤ (1 - ζ) / 2; linarith, div_nonneg (by linarith) hb.le,
        div_nonneg (by linarith) hb.le]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    · rw [Fin.sum_univ_three]
      refine Prod.ext ?_ ?_
      · simp only [corner, ht, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        change _ * b + _ * f' + _ * f = s
        field_simp
        ring
      · simp only [corner, ht, outward_false, outward_true, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp
        ring

section Meet

variable {F : Fin (n + 1) → Bool → ℝ}

/-- A function of the ends of the lines, extended to the triangles. -/
def value (t : Fin n → Bool) (F : Fin (n + 1) → Bool → ℝ) (i : Fin n) (q : Fin 3 → ℝ) : ℝ :=
  q 0 * F i.castSucc false + q 1 * F i.succ (t i) + q 2 * F i.castSucc true

variable (hF : ∀ i : Fin n, F i.succ (!t i) = F i.castSucc (!t i))

include hF

/-- Lines that meet in a point have the same value there. -/
theorem line_value_eq {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) {i k : Fin (n + 1)} (h : i ≤ k)
    (he : x.height i ζ = x.height k ζ) :
    (1 - ζ) / 2 * F i false + (1 + ζ) / 2 * F i true =
      (1 - ζ) / 2 * F k false + (1 + ζ) / 2 * F k true := by
  unfold height at he
  have h₁ := mul_le_mul_of_nonneg_left (x.antitone_line false h)
    (by linarith [hζ.2] : 0 ≤ (1 - ζ) / 2)
  have h₂ := mul_le_mul_of_nonneg_left (x.antitone_line true h)
    (by linarith [hζ.1] : 0 ≤ (1 + ζ) / 2)
  simp only at h₁ h₂
  refine congrArg₂ (· + ·) ?_ ?_
  · rcases eq_or_ne ((1 - ζ) / 2) 0 with h₀ | h₀
    · rw [h₀, zero_mul, zero_mul]
    · rw [eq_of_eq x.line_lt x.line_succ hF h (mul_left_cancel₀ h₀ (by linarith))]
  · rcases eq_or_ne ((1 + ζ) / 2) 0 with h₀ | h₀
    · rw [h₀, zero_mul, zero_mul]
    · rw [eq_of_eq x.line_lt x.line_succ hF h (mul_left_cancel₀ h₀ (by linarith))]

/-- A point of a triangle is between its lines.  On one of them it has the value of the line. -/
theorem between (i : Fin n) (q : stdSimplex ℝ (Fin 3)) {p : ℝ × ℝ}
    (hp : ∑ j, q j • x.corner i j = p) :
    (x.height i.succ p.2 ≤ p.1 ∧ p.1 ≤ x.height i.castSucc p.2) ∧
      (p.1 = x.height i.succ p.2 → value t F i q =
        (1 - p.2) / 2 * F i.succ false + (1 + p.2) / 2 * F i.succ true) ∧
      (p.1 = x.height i.castSucc p.2 → value t F i q =
        (1 - p.2) / 2 * F i.castSucc false + (1 + p.2) / 2 * F i.castSucc true) := by
  subst hp
  have h₀ := q.2.1 0
  have h₁ := q.2.1 1
  have h₂ := q.2.1 2
  have h : q.1 0 + q.1 1 + q.1 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact q.2.2
  have e : ∀ i, q i = q.1 i := fun _ => rfl
  have hl := x.line_lt i
  have hs := x.line_succ i
  have hF' := hF i
  simp only [Fin.sum_univ_three, corner, e, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, height,
    value]
  generalize q.1 0 = a at *
  generalize q.1 1 = b at *
  generalize q.1 2 = c at *
  cases ht : t i <;> rw [ht] at hl hs hF' <;>
    simp only [Bool.not_true, Bool.not_false] at hs hF' <;> rw [hs, hF'] <;>
    simp only [outward_false, outward_true]
  · generalize x.line i.castSucc false = u at *
    generalize x.line i.succ false = u' at *
    generalize x.line i.castSucc true = v at *
    rw [show (1 - (a * -1 + b * -1 + c * 1)) / 2 = a + b by linarith,
      show (1 + (a * -1 + b * -1 + c * 1)) / 2 = c by linarith]
    have h₃ := mul_nonneg h₀ (sub_nonneg.2 hl.le)
    have h₄ := mul_nonneg h₁ (sub_nonneg.2 hl.le)
    refine ⟨⟨by linarith, by linarith⟩, fun h' => ?_, fun h' => ?_⟩
    · rw [(mul_eq_zero.1 (by linarith : a * (u - u') = 0)).resolve_right (sub_pos.2 hl).ne']
      ring
    · rw [(mul_eq_zero.1 (by linarith : b * (u - u') = 0)).resolve_right (sub_pos.2 hl).ne']
      ring
  · generalize x.line i.castSucc false = u at *
    generalize x.line i.succ true = v' at *
    generalize x.line i.castSucc true = v at *
    rw [show (1 - (a * -1 + b * 1 + c * 1)) / 2 = a by linarith,
      show (1 + (a * -1 + b * 1 + c * 1)) / 2 = b + c by linarith]
    have h₃ := mul_nonneg h₁ (sub_nonneg.2 hl.le)
    have h₄ := mul_nonneg h₂ (sub_nonneg.2 hl.le)
    refine ⟨⟨by linarith, by linarith⟩, fun h' => ?_, fun h' => ?_⟩
    · rw [(mul_eq_zero.1 (by linarith : c * (v - v') = 0)).resolve_right (sub_pos.2 hl).ne']
      ring
    · rw [(mul_eq_zero.1 (by linarith : b * (v - v') = 0)).resolve_right (sub_pos.2 hl).ne']
      ring

/-- **The triangles of a row meet in common faces only.** -/
theorem sum_eq_of_eq {i i' : Fin n} {q q' : stdSimplex ℝ (Fin 3)}
    (h : ∑ j, q j • x.corner i j = ∑ j, q' j • x.corner i' j) :
    value t F i q = value t F i' q' := by
  have key : ∀ {i i' : Fin n} {q q' : stdSimplex ℝ (Fin 3)}, i < i' →
      ∑ j, q j • x.corner i j = ∑ j, q' j • x.corner i' j → value t F i q = value t F i' q' := by
    intro i i' q q' hi h
    obtain ⟨⟨h₁, -⟩, h₂, -⟩ := x.between hF i q h
    obtain ⟨⟨-, h₃⟩, -, h₄⟩ := x.between hF i' q' rfl
    have hm := x.sum_corner_mem i' q'
    have hle : i.succ ≤ i'.castSucc := Fin.succ_le_castSucc_iff.2 hi
    have h₅ := x.antitone_height hm.2 hle
    simp only at h₅
    rw [h₂ (le_antisymm (h₃.trans h₅) h₁), h₄ (le_antisymm h₃ (h₅.trans h₁)),
      x.line_value_eq hF hm.2 hle (le_antisymm (h₁.trans h₃) h₅)]
  rcases lt_trichotomy i i' with hi | rfl | hi
  · exact key hi h
  · have hl := x.line_lt i
    have hs := x.line_succ i
    have e : ∀ i, q i = q.1 i := fun _ => rfl
    have e' : ∀ i, q' i = q'.1 i := fun _ => rfl
    have h₀ : q.1 0 + q.1 1 + q.1 2 = 1 := by
      rw [← Fin.sum_univ_three]
      exact q.2.2
    have h₁ : q'.1 0 + q'.1 1 + q'.1 2 = 1 := by
      rw [← Fin.sum_univ_three]
      exact q'.2.2
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h
    simp only [Fin.sum_univ_three, corner, e, e', Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h₂ h₃
    suffices h : q.1 0 = q'.1 0 ∧ q.1 1 = q'.1 1 ∧ q.1 2 = q'.1 2 by
      simp only [value, e, e', h]
    have hl' := (sub_pos.2 hl).ne'
    cases ht : t i <;> rw [ht] at hl' h₂ h₃ <;> simp only [outward_false, outward_true] at h₃
    · have h₄ : (q.1 0 - q'.1 0) * (x.line i.castSucc false - x.line i.succ false) = 0 := by
        linear_combination h₂ - x.line i.succ false * (h₀ - h₁) -
          (x.line i.castSucc true - x.line i.succ false) / 2 * (h₃ + h₀ - h₁)
      have h₅ := (mul_eq_zero.1 h₄).resolve_right hl'
      exact ⟨by linarith, by linarith, by linarith⟩
    · have h₄ : (q.1 2 - q'.1 2) * (x.line i.castSucc true - x.line i.succ true) = 0 := by
        linear_combination h₂ - x.line i.succ true * (h₀ - h₁) -
          (x.line i.castSucc false - x.line i.succ true) / 2 * (h₀ - h₁ - h₃)
      have h₅ := (mul_eq_zero.1 h₄).resolve_right hl'
      exact ⟨by linarith, by linarith, by linarith⟩
  · exact (key hi h.symm).symm

/-- The value of a point on the first line. -/
theorem value_of_zero {i : Fin n} {q : stdSimplex ℝ (Fin 3)} {ζ : ℝ}
    (h : ∑ j, q j • x.corner i j = (1, ζ)) :
    value t F i q = (1 - ζ) / 2 * F 0 false + (1 + ζ) / 2 * F 0 true := by
  obtain ⟨⟨-, h₁⟩, -, h₂⟩ := x.between hF i q h
  have hζ : ζ ∈ Icc (-1 : ℝ) 1 := (h ▸ x.sum_corner_mem i q : (1, ζ) ∈ stripBox).2
  have h₃ : x.height 0 ζ = 1 := by
    rw [height, x.line_zero, x.line_zero]
    ring
  have h₄ : x.height i.castSucc ζ ≤ x.height 0 ζ := x.antitone_height hζ (Fin.zero_le _)
  have h₅ : x.height i.castSucc ζ = 1 := le_antisymm (h₄.trans_eq h₃) h₁
  rw [h₂ h₅.symm, ← x.line_value_eq hF hζ (Fin.zero_le i.castSucc) (h₃.trans h₅.symm)]

/-- The value of a point on the last line. -/
theorem value_of_last {i : Fin n} {q : stdSimplex ℝ (Fin 3)} {ζ : ℝ}
    (h : ∑ j, q j • x.corner i j = (0, ζ)) : value t F i q =
      (1 - ζ) / 2 * F (Fin.last n) false + (1 + ζ) / 2 * F (Fin.last n) true := by
  obtain ⟨⟨h₁, -⟩, h₂, -⟩ := x.between hF i q h
  have hζ : ζ ∈ Icc (-1 : ℝ) 1 := (h ▸ x.sum_corner_mem i q : (0, ζ) ∈ stripBox).2
  have h₃ : x.height (Fin.last n) ζ = 0 := by
    rw [height, x.line_last, x.line_last]
    ring
  have h₄ : x.height (Fin.last n) ζ ≤ x.height i.succ ζ := x.antitone_height hζ (Fin.le_last _)
  have h₅ : x.height i.succ ζ = 0 := le_antisymm h₁ (h₃.symm.trans_le h₄)
  rw [h₂ h₅.symm, x.line_value_eq hF hζ (Fin.le_last i.succ) (h₅.trans h₃.symm)]

end Meet

/-- **The triangles of a row on a sheet**, moved by a bijection of the strips. -/
def _root_.FurtherTheory.GraphHQFT.RibbonGraph.StripMap.rowFace {W : HQFT.Cobordism.{0} 2}
    {Γ : RibbonGraph W} (A : Γ.StripMap) (a : Γ.Flank) (i : Fin n) :
    C(stdSimplex ℝ (Fin 3), W.W) where
  toFun q := sheet a (A.map a.1 (∑ j, q j • x.corner i j))
  continuous_toFun := ((continuousOn_sheet a).comp (A.continuousOn _)
    (A.bijOn _).mapsTo).comp_continuous (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const) (x.sum_corner_mem i)

/-- **The triangles of a row on a sheet.** -/
def face {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (a : Γ.Flank) (i : Fin n) :
    C(stdSimplex ℝ (Fin 3), W.W) where
  toFun q := sheet a (∑ j, q j • x.corner i j)
  continuous_toFun := (continuousOn_sheet a).comp_continuous (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).smul continuous_const) (x.sum_corner_mem i)

end Row

end FurtherTheory.GraphHQFT.RibbonGraph

end
