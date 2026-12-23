/-
The collapse of the edge of the figure-eight knot in its H-triangulation: formulas.
-/
import Canon.Lemmas.FurtherTheory.FiveTwoCollapse.Formulas

/-!
# The collapse of the edge of the figure-eight knot: formulas

The H-triangulation of the figure-eight knot has one tetrahedron more than the ideal triangulation
of its complement.  That tetrahedron is folded around the edge of the knot and inserted at a side
of the other two.  Collapsing the edge to a point gives a map of the three tetrahedra to the two,
piecewise polynomial in barycentric coordinates, with an inverse off the edge.

## Main results

* `FurtherTheorems.FigureEight.down_glued`, `FurtherTheorems.FigureEight.up_glued`: the two maps respect
  the gluings.
* `FurtherTheorems.FigureEight.up_down`, `FurtherTheorems.FigureEight.down_up`: they are inverse to each
  other off the edge of the knot.
-/

noncomputable section

open FurtherTheory.FiveTwoCollapse (Bary)

namespace FurtherTheorems.FigureEight

variable {A B : Type*}

/-- Functions on the two tetrahedra of the ideal triangulation that agree on the glued sides. -/
structure IdealGlued (r : Bool → ℝ → ℝ → ℝ → ℝ → B) : Prop where
  f0 : ∀ {a b c}, Bary 0 a b c → r false 0 a b c = r true a b 0 c
  f1 : ∀ {a b c}, Bary 0 a b c → r false a 0 b c = r true a b c 0
  f2 : ∀ {a b c}, Bary 0 a b c → r false a b 0 c = r true 0 a b c
  f3 : ∀ {a b c}, Bary 0 a b c → r false a b c 0 = r true a 0 b c

/-- Functions on the three tetrahedra of the H-triangulation that agree on the glued sides. -/
structure HGlued (q : Fin 3 → ℝ → ℝ → ℝ → ℝ → A) : Prop where
  f00 : ∀ {a b c}, Bary 0 a b c → q 0 0 a b c = q 0 a 0 b c
  f02 : ∀ {a b c}, Bary 0 a b c → q 0 a b 0 c = q 1 a 0 b c
  f03 : ∀ {a b c}, Bary 0 a b c → q 0 a b c 0 = q 2 a b c 0
  f10 : ∀ {a b c}, Bary 0 a b c → q 1 0 a b c = q 2 a b 0 c
  f12 : ∀ {a b c}, Bary 0 a b c → q 1 a b 0 c = q 2 0 a b c
  f13 : ∀ {a b c}, Bary 0 a b c → q 1 a b c 0 = q 2 a 0 b c

/-- The collapse on the tetrahedra of the H-triangulation. -/
def down (r : Bool → ℝ → ℝ → ℝ → ℝ → B) : Fin 3 → ℝ → ℝ → ℝ → ℝ → B
  | 0, a, b, c, d => if b ≤ (a + b) * (1 - c / 2) then
      r true ((a + b) * (1 - c / 2) - b) b (c + d) ((a + b) * (c / 2))
      else r false ((a + b) * (1 - c / 2)) (c + d) (b - (a + b) * (1 - c / 2)) a
  | 1, a, b, c, d => r false ((1 - b / 2) * a) b (c + b / 2 * a) d
  | 2, a, b, c, d => if c / 2 * b ≤ (1 - c / 2) * a then
      r true ((1 - c / 2) * a - c / 2 * b) b c (d + c / 2 * (a + b))
      else r false ((1 - c / 2) * (a + b)) c (c / 2 * b - (1 - c / 2) * a) (a + d)

theorem down_zero_of_ge {r : Bool → ℝ → ℝ → ℝ → ℝ → B} (h : IdealGlued r) {a b c d : ℝ}
    (hx : Bary a b c d) (hle : (a + b) * (1 - c / 2) ≤ b) :
    down r 0 a b c d =
      r false ((a + b) * (1 - c / 2)) (c + d) (b - (a + b) * (1 - c / 2)) a := by
  rw [down]
  split_ifs with hle'
  · have e := le_antisymm hle hle'
    have := h.f2 (a := b) (b := c + d) (c := a)
      ⟨le_rfl, hx.h1, add_nonneg hx.h2 hx.h3, hx.h0, by linarith [hx.sum]⟩
    rw [e, sub_self, this]
    congr 1
    linarith
  · rfl

theorem down_two_of_ge {r : Bool → ℝ → ℝ → ℝ → ℝ → B} (h : IdealGlued r) {a b c d : ℝ}
    (hx : Bary a b c d) (hle : (1 - c / 2) * a ≤ c / 2 * b) :
    down r 2 a b c d =
      r false ((1 - c / 2) * (a + b)) c (c / 2 * b - (1 - c / 2) * a) (a + d) := by
  rw [down]
  split_ifs with hle'
  · have e := le_antisymm hle hle'
    have := h.f2 (a := b) (b := c) (c := a + d)
      ⟨le_rfl, hx.h1, hx.h2, add_nonneg hx.h0 hx.h3, by linarith [hx.sum]⟩
    rw [e, sub_self]
    convert this.symm using 2 <;> linarith
  · rfl

theorem down_glued {r : Bool → ℝ → ℝ → ℝ → ℝ → B} (h : IdealGlued r) : HGlued (down r) where
  f00 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    have hb : 0 ≤ a * (1 - b / 2) := mul_nonneg h1 (by linarith)
    rw [down_zero_of_ge h ⟨le_rfl, h1, h2, h3, hs⟩ (by nlinarith), down, if_pos (by simpa using hb)]
    have := h.f3 (a := a * (1 - b / 2)) (b := b + c) (c := a * (b / 2))
      ⟨le_rfl, hb, by linarith, by positivity, by linarith⟩
    convert this using 2 <;> ring
  f02 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [down, if_pos (by linarith), down]
    have := h.f1 (a := a) (b := b) (c := c) ⟨le_rfl, h1, h2, h3, hs⟩
    convert this.symm using 2 <;> ring
  f03 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rcases le_total b ((a + b) * (1 - c / 2)) with hle | hle
    · rw [down, if_pos hle, down, if_pos (by linarith)]
      congr 1 <;> ring
    · rw [down_zero_of_ge h ⟨h1, h2, h3, le_rfl, by linarith⟩ hle,
        down_two_of_ge h ⟨h1, h2, h3, le_rfl, by linarith⟩ (by linarith)]
      congr 1 <;> ring
  f10 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [down, down, if_pos (by linarith)]
    have := h.f0 (a := a) (b := b) (c := c) ⟨le_rfl, h1, h2, h3, hs⟩
    convert this using 2 <;> ring
  f12 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [down_two_of_ge h ⟨le_rfl, h1, h2, h3, hs⟩ (by rw [mul_zero]; positivity), down]
    congr 1 <;> ring
  f13 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    have hb : 0 ≤ (1 - b / 2) * a := mul_nonneg (by linarith) h1
    rw [down, down, if_pos (by simpa using hb)]
    have := h.f3 (a := (1 - b / 2) * a) (b := b) (c := c + b / 2 * a)
      ⟨le_rfl, hb, h2, by positivity, by linarith⟩
    convert this using 2 <;> ring

/-- The inverse of the collapse on the tetrahedra of the ideal triangulation. -/
def up (q : Fin 3 → ℝ → ℝ → ℝ → ℝ → A) : Bool → ℝ → ℝ → ℝ → ℝ → A
  | true, a, b, c, d => if c / 2 * (1 - c) ≤ d then
      q 2 ((a + b) / (1 - c / 2) - b) b c ((d - c / 2 * (1 - c)) / (1 - c / 2))
      else q 0 (a + d) b (2 * d / (1 - c)) (c - 2 * d / (1 - c))
  | false, a, b, c, d => if b / 2 * (1 - b) ≤ c + d then
      if a + c ≤ a / (1 - b / 2) then
        q 2 (a / (1 - b / 2) - (a + c)) (a + c) b (1 - b - a / (1 - b / 2))
      else q 1 (a / (1 - b / 2)) b (a + c - a / (1 - b / 2)) d
      else q 0 d (a + c) (2 * (c + d) / (1 - b)) (b - 2 * (c + d) / (1 - b))

theorem vertex_eq {q : Fin 3 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q) :
    q 2 0 0 1 0 = q 1 0 0 0 1 := by
  have v0 : Bary 0 1 0 0 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have v1 : Bary 0 0 1 0 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have v2 : Bary 0 0 0 1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [← h.f12 v1, h.f10 v0, ← h.f13 v0, h.f12 v0, ← h.f10 v1, h.f13 v2, h.f12 v2]

theorem up_false_of_ge {q : Fin 3 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q) {a b c d : ℝ}
    (hx : Bary a b c d) (hle : b / 2 * (1 - b) ≤ c + d) (hge : a / (1 - b / 2) ≤ a + c) :
    up q false a b c d = q 1 (a / (1 - b / 2)) b (a + c - a / (1 - b / 2)) d := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := hx
  rw [up, if_pos hle]
  split_ifs with h'
  · have e := le_antisymm hge h'
    have := h.f12 (a := a + c) (b := b) (c := d) ⟨le_rfl, by linarith, h1, h3, by linarith⟩
    rw [e, sub_self, this]
    congr 1
    linarith
  · rfl

theorem up_glued {q : Fin 3 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q) : IdealGlued (up q) where
  f0 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [up_false_of_ge h ⟨le_rfl, h1, h2, h3, hs⟩ (by nlinarith) (by simpa using h2), up,
      if_pos (by linarith)]
    have := h.f10 (a := a) (b := b) (c := c) ⟨le_rfl, h1, h2, h3, hs⟩
    convert this using 2 <;> ring
  f1 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [up_false_of_ge h ⟨h1, le_rfl, h2, h3, by linarith⟩ (by linarith) (by simpa using h2), up]
    split_ifs with hle
    · have hc : c * (1 - c) = 0 := le_antisymm (by linarith) (mul_nonneg h3 (by linarith))
      rcases mul_eq_zero.1 hc with rfl | hc
      · have e1 := h.f03 (a := a) (b := b) (c := 0) ⟨le_rfl, h1, h2, h3, hs⟩
        have e2 := h.f02 (a := a) (b := b) (c := 0) ⟨le_rfl, h1, h2, h3, hs⟩
        convert e2.symm.trans e1 using 2 <;> ring
      · obtain rfl : c = 1 := by linarith
        obtain rfl : a = 0 := by linarith
        obtain rfl : b = 0 := by linarith
        convert (vertex_eq h).symm using 2 <;> norm_num
    · have := h.f02 (a := a) (b := b) (c := c) ⟨le_rfl, h1, h2, h3, hs⟩
      convert this.symm using 2 <;> ring
  f2 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    have hb : 0 < 1 - b / 2 := by linarith
    have hab : a ≤ a / (1 - b / 2) := by
      rw [le_div_iff₀ hb]
      nlinarith
    rcases le_or_gt (b / 2 * (1 - b)) c with hle | hlt
    · rw [up, if_pos hle, up, if_pos (by linarith), if_pos (by linarith)]
      congr 1
      · ring
      · ring
      · rw [eq_div_iff hb.ne', sub_mul, div_mul_cancel₀ _ hb.ne']
        linear_combination -hs
    · rw [up, if_neg (by linarith), up, if_neg (by linarith)]
      congr 1 <;> ring
  f3 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    have hb : 0 < 1 - b / 2 := by linarith
    rcases le_or_gt (b / 2 * (1 - b)) c with hle | hlt
    · have hac : a / (1 - b / 2) ≤ a + c := by
        rw [div_le_iff₀ hb]
        nlinarith
      rw [up_false_of_ge h ⟨h1, h2, h3, le_rfl, by linarith⟩ (by linarith) hac, up, if_pos hle]
      have := h.f13 (a := a / (1 - b / 2)) (b := b) (c := a + c - a / (1 - b / 2))
        ⟨le_rfl, by positivity, h2, by linarith, by linarith⟩
      convert this using 2
      · ring
      · rw [div_eq_iff hb.ne', sub_mul, div_mul_cancel₀ _ hb.ne']
        linear_combination (b / 2) * hs
    · have hb1 : 0 < 1 - b := by
        rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with rfl | hb1
        · norm_num at hlt; linarith
        · linarith
      have hc : 2 * c / (1 - b) ≤ b := by
        rw [div_le_iff₀ hb1]
        linarith
      rw [up, if_neg (by linarith), up, if_neg (by linarith)]
      have := h.f00 (a := a + c) (b := 2 * c / (1 - b)) (c := b - 2 * c / (1 - b))
        ⟨le_rfl, by linarith, by positivity, by linarith, by linarith⟩
      convert this using 2 <;> ring

theorem up_down {r : Bool → ℝ → ℝ → ℝ → ℝ → B} (h : IdealGlued r)
    {q : Fin 3 → ℝ → ℝ → ℝ → ℝ → B}
    (hq : ∀ {k a b c d}, Bary a b c d → q k a b c d = down r k a b c d)
    {k : Bool} {a b c d : ℝ} (hx : Bary a b c d) : up q k a b c d = r k a b c d := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := id hx
  cases k
  · have hb : 0 < 1 - b / 2 := by linarith
    have hA : (1 - b / 2) * (a / (1 - b / 2)) = a := mul_div_cancel₀ _ hb.ne'
    have hA0 : 0 ≤ a / (1 - b / 2) := by positivity
    rcases le_or_gt (b / 2 * (1 - b)) (c + d) with hle | hlt
    · rcases le_or_gt (a + c) (a / (1 - b / 2)) with hle' | hlt'
      · have hA1 : a / (1 - b / 2) ≤ 1 - b := by
          rw [div_le_iff₀ hb]
          linarith
        rw [up, if_pos hle, if_pos hle', hq ⟨by linarith, by linarith, h1, by linarith, by linarith⟩,
          down_two_of_ge h ⟨by linarith, by linarith, h1, by linarith, by linarith⟩ (by linarith)]
        congr 1 <;> linarith
      · rw [up, if_pos hle, if_neg (by linarith), hq ⟨hA0, h1, by linarith, h3, by linarith⟩, down]
        congr 1
        linarith
    · have hb1 : 0 < 1 - b := by
        rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with rfl | hb1
        · norm_num at hlt; linarith
        · linarith
      have hC : 0 ≤ 2 * (c + d) / (1 - b) := by positivity
      have hC' : 2 * (c + d) / (1 - b) ≤ b := by
        rw [div_le_iff₀ hb1]
        linarith
      have hM : (1 - b) * (2 * (c + d) / (1 - b)) = 2 * (c + d) := mul_div_cancel₀ _ hb1.ne'
      have hS : d + (a + c) = 1 - b := by linarith
      rw [up, if_neg (by linarith), hq ⟨h3, by linarith, hC, by linarith, by linarith⟩,
        down_zero_of_ge h ⟨h3, by linarith, hC, by linarith, by linarith⟩
          (by rw [hS]; linarith), hS]
      congr 1 <;> linarith
  · have hc : 0 < 1 - c / 2 := by linarith
    rcases le_or_gt (c / 2 * (1 - c)) d with hle | hlt
    · have hb : b ≤ (a + b) / (1 - c / 2) := by
        rw [le_div_iff₀ hc]
        nlinarith
      have hd : 0 ≤ (d - c / 2 * (1 - c)) / (1 - c / 2) := div_nonneg (by linarith) hc.le
      have hsum : (a + b) / (1 - c / 2) + (d - c / 2 * (1 - c)) / (1 - c / 2) = 1 - c := by
        rw [← add_div, div_eq_iff hc.ne']
        linear_combination hs
      have hA : (1 - c / 2) * ((a + b) / (1 - c / 2)) = a + b := mul_div_cancel₀ _ hc.ne'
      rw [up, if_pos hle, hq ⟨by linarith, h1, h2, hd, by linarith⟩, down, if_pos (by linarith)]
      congr 1
      · linarith
      · linear_combination hsum - hA - hs
    · have hc1 : 0 < 1 - c := by
        rcases eq_or_lt_of_le (show c ≤ 1 by linarith) with rfl | hc1
        · norm_num at hlt; linarith
        · linarith
      have hC : 0 ≤ 2 * d / (1 - c) := by positivity
      have hC' : 2 * d / (1 - c) ≤ c := by
        rw [div_le_iff₀ hc1]
        linarith
      have hM : (1 - c) * (2 * d / (1 - c)) = 2 * d := mul_div_cancel₀ _ hc1.ne'
      have hS : a + d + b = 1 - c := by linarith
      rw [up, if_neg (by linarith), hq ⟨by linarith, h1, hC, by linarith, by linarith⟩, down, hS,
        if_pos (by linarith)]
      congr 1 <;> linarith

theorem down_up {q : Fin 3 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q)
    {r : Bool → ℝ → ℝ → ℝ → ℝ → A}
    (hr : ∀ {k a b c d}, Bary a b c d → r k a b c d = up q k a b c d)
    {k : Fin 3} {a b c d : ℝ} (hx : Bary a b c d) (hk : k = 0 → 0 < a + b) :
    down r k a b c d = q k a b c d := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := id hx
  fin_cases k
  · have hab : 0 < a + b := hk rfl
    have hc : 0 < 1 - c / 2 := by linarith
    have hS : 1 - (c + d) = a + b := by linarith
    have hA : (a + b) * (1 - c / 2) / (1 - c / 2) = a + b := mul_div_cancel_right₀ _ hc.ne'
    have hA0 : 0 ≤ (a + b) * (1 - c / 2) := by positivity
    have hD : 0 ≤ (a + b) * (c / 2) := by positivity
    have hC : 2 * ((a + b) * (c / 2)) / (a + b) = c := by
      rw [div_eq_iff hab.ne']
      ring
    change down r 0 a b c d = q 0 a b c d
    rcases le_or_gt b ((a + b) * (1 - c / 2)) with hle | hlt
    · rw [down, if_pos hle, hr ⟨by linarith, h1, by linarith, hD, by linarith⟩, up, hS]
      rcases eq_or_lt_of_le h3 with rfl | hd
      · rw [if_pos (by linarith), h.f03 ⟨le_rfl, h0, h1, h2, by linarith⟩]
        have hz : (a + b) * (c / 2) - (c + 0) / 2 * (a + b) = 0 := by ring
        rw [hz, zero_div, add_zero, sub_add_cancel, hA, add_sub_cancel_right]
      · rw [if_neg (by nlinarith), hC]
        congr 1 <;> linarith
    · have hE : 2 * (b - (a + b) * (1 - c / 2) + a) / (a + b) = c := by
        rw [div_eq_iff hab.ne']
        ring
      rw [down, if_neg (by linarith), hr ⟨hA0, by linarith, by linarith, h0, by linarith⟩, up, hS]
      rcases eq_or_lt_of_le h3 with rfl | hd
      · rw [if_pos (by linarith), h.f03 ⟨le_rfl, h0, h1, h2, by linarith⟩, add_zero, hA,
          if_pos (by linarith)]
        congr 1 <;> linarith
      · rw [if_neg (by nlinarith), hE]
        congr 1 <;> linarith
  · have hb : 0 < 1 - b / 2 := by linarith
    change down r 1 a b c d = q 1 a b c d
    have hA : (1 - b / 2) * a / (1 - b / 2) = a := mul_div_cancel_left₀ _ hb.ne'
    have hA0 : 0 ≤ (1 - b / 2) * a := by positivity
    have hA1 : 0 ≤ b / 2 * a := by positivity
    have hB : 0 ≤ b / 2 * (1 - b / 2) := by positivity
    rw [down, hr ⟨hA0, h1, by linarith, h3, by linarith⟩,
      up_false_of_ge h ⟨hA0, h1, by linarith, h3, by linarith⟩ (by nlinarith) (by linarith), hA]
    congr 1
    linarith
  · have hc : 0 < 1 - c / 2 := by linarith
    have hA : (1 - c / 2) * (a + b) / (1 - c / 2) = a + b := mul_div_cancel_left₀ _ hc.ne'
    have hA0 : 0 ≤ (1 - c / 2) * (a + b) := by positivity
    have hD : 0 ≤ c / 2 * (a + b) := by positivity
    have hE : 0 ≤ (1 - c / 2) * d := by positivity
    change down r 2 a b c d = q 2 a b c d
    rcases le_or_gt (c / 2 * b) ((1 - c / 2) * a) with hle | hlt
    · have hF : (d + c / 2 * (a + b) - c / 2 * (1 - c)) / (1 - c / 2) = d := by
        rw [div_eq_iff hc.ne']
        linear_combination c / 2 * hs
      have hG : (1 - c / 2) * a - c / 2 * b + b = (1 - c / 2) * (a + b) := by ring
      rw [down, if_pos hle, hr ⟨by linarith, h1, h2, by linarith, by linarith⟩, up, hF, hG, hA,
        if_pos (by nlinarith), add_sub_cancel_right]
    · rw [down, if_neg (by linarith), hr ⟨hA0, h2, by linarith, by linarith, by linarith⟩, up, hA,
        if_pos (by nlinarith), if_pos (by linarith)]
      congr 1 <;> linarith

end FurtherTheorems.FigureEight

end
