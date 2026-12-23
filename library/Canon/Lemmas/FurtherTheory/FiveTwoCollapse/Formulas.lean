import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The collapse of the knot edge of `5₂`: formulas

The H-triangulation of `5₂` has one tetrahedron more than the ideal triangulation of its
complement.  That tetrahedron is folded around the edge of the knot.  Collapsing the edge to a
point gives a map of the four tetrahedra to the three, piecewise polynomial in barycentric
coordinates, with an inverse off the edge.

## Main results

* `FurtherTheory.FiveTwoCollapse.down_glued`, `FurtherTheory.FiveTwoCollapse.up_glued`: the two
  maps respect the gluings.
* `FurtherTheory.FiveTwoCollapse.up_down`, `FurtherTheory.FiveTwoCollapse.down_up`: they are
  inverse to each other off the edge of the knot.
-/

noncomputable section

namespace FurtherTheory.FiveTwoCollapse

variable {A B : Type*}

/-- Barycentric coordinates in a tetrahedron. -/
structure Bary (a b c d : ℝ) : Prop where
  h0 : 0 ≤ a
  h1 : 0 ≤ b
  h2 : 0 ≤ c
  h3 : 0 ≤ d
  sum : a + b + c + d = 1

/-- Functions on the three tetrahedra of the ideal triangulation that agree on the glued sides. -/
structure IdealGlued (r : Fin 3 → ℝ → ℝ → ℝ → ℝ → B) : Prop where
  f00 : ∀ {a b c}, Bary 0 a b c → r 0 0 a b c = r 2 a b c 0
  f01 : ∀ {a b c}, Bary 0 a b c → r 0 a 0 b c = r 2 a b 0 c
  f02 : ∀ {a b c}, Bary 0 a b c → r 0 a b 0 c = r 1 a b c 0
  f03 : ∀ {a b c}, Bary 0 a b c → r 0 a b c 0 = r 1 0 a b c
  f11 : ∀ {a b c}, Bary 0 a b c → r 1 a 0 b c = r 2 0 a b c
  f12 : ∀ {a b c}, Bary 0 a b c → r 1 a b 0 c = r 2 a 0 b c

/-- Functions on the four tetrahedra of the H-triangulation that agree on the glued sides. -/
structure HGlued (q : Fin 4 → ℝ → ℝ → ℝ → ℝ → A) : Prop where
  f00 : ∀ {a b c}, Bary 0 a b c → q 0 0 a b c = q 0 a 0 b c
  f02 : ∀ {a b c}, Bary 0 a b c → q 0 a b 0 c = q 2 0 a b c
  f03 : ∀ {a b c}, Bary 0 a b c → q 0 a b c 0 = q 1 a b c 0
  f10 : ∀ {a b c}, Bary 0 a b c → q 1 0 a b c = q 3 a b c 0
  f11 : ∀ {a b c}, Bary 0 a b c → q 1 a 0 b c = q 3 a b 0 c
  f12 : ∀ {a b c}, Bary 0 a b c → q 1 a b 0 c = q 2 a b c 0
  f21 : ∀ {a b c}, Bary 0 a b c → q 2 a 0 b c = q 3 0 a b c
  f22 : ∀ {a b c}, Bary 0 a b c → q 2 a b 0 c = q 3 a 0 b c

/-- The collapse on the tetrahedra of the H-triangulation. -/
def down (r : Fin 3 → ℝ → ℝ → ℝ → ℝ → B) : Fin 4 → ℝ → ℝ → ℝ → ℝ → B
  | 0, a, b, c, d => if b ≤ (a + b) * (1 - c / 2) then
      r 0 ((a + b) * (1 - c / 2) - b) b (c + d) ((a + b) * (c / 2))
      else r 2 ((a + b) * (1 - c / 2)) (c + d) a (b - (a + b) * (1 - c / 2))
  | 1, a, b, c, d => if c / 2 * b ≤ (1 - c / 2) * a then
      r 0 ((1 - c / 2) * a - c / 2 * b) b c (d + c / 2 * (a + b))
      else r 2 ((1 - c / 2) * (a + b)) c (a + d) (c / 2 * b - (1 - c / 2) * a)
  | 2, a, b, c, d => r 1 a b c d
  | 3, a, b, c, d => r 2 ((1 - b / 2) * a) b c (d + b / 2 * a)

theorem down_zero_of_ge {r : Fin 3 → ℝ → ℝ → ℝ → ℝ → B} (h : IdealGlued r) {a b c d : ℝ}
    (hx : Bary a b c d) (hle : (a + b) * (1 - c / 2) ≤ b) :
    down r 0 a b c d = r 2 ((a + b) * (1 - c / 2)) (c + d) a (b - (a + b) * (1 - c / 2)) := by
  rw [down]
  split_ifs with hle'
  · have e := le_antisymm hle hle'
    have := @IdealGlued.f00 _ _ h b (c + d) a ⟨le_rfl, hx.h1, add_nonneg hx.h2 hx.h3, hx.h0, by linarith [hx.sum]⟩
    rw [e, sub_self, ← this]
    congr 1
    linarith
  · rfl

theorem down_one_of_ge {r : Fin 3 → ℝ → ℝ → ℝ → ℝ → B} (h : IdealGlued r) {a b c d : ℝ}
    (hx : Bary a b c d) (hle : (1 - c / 2) * a ≤ c / 2 * b) :
    down r 1 a b c d = r 2 ((1 - c / 2) * (a + b)) c (a + d) (c / 2 * b - (1 - c / 2) * a) := by
  rw [down]
  split_ifs with hle'
  · have e := le_antisymm hle hle'
    have := @IdealGlued.f00 _ _ h b c (a + d) ⟨le_rfl, hx.h1, hx.h2, add_nonneg hx.h0 hx.h3, by linarith [hx.sum]⟩
    rw [e, sub_self]
    convert this using 2 <;> linarith
  · rfl

theorem down_glued {r : Fin 3 → ℝ → ℝ → ℝ → ℝ → B} (h : IdealGlued r) : HGlued (down r) where
  f00 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    have hb : 0 ≤ a * (1 - b / 2) := mul_nonneg h1 (by linarith)
    rw [down_zero_of_ge h ⟨le_rfl, h1, h2, h3, hs⟩ (by nlinarith), down, if_pos (by simpa using hb)]
    have := @IdealGlued.f01 _ _ h (a * (1 - b / 2)) (b + c) (a * (b / 2))
      ⟨le_rfl, hb, by linarith, by positivity, by linarith⟩
    convert this.symm using 2 <;> ring
  f02 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [down, if_pos (by linarith), down]
    have := @IdealGlued.f03 _ _ h a b c ⟨le_rfl, h1, h2, h3, hs⟩
    convert this using 2 <;> ring
  f03 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rcases le_total b ((a + b) * (1 - c / 2)) with hle | hle
    · rw [down, if_pos hle, down, if_pos (by linarith)]
      congr 1 <;> ring
    · rw [down_zero_of_ge h ⟨h1, h2, h3, le_rfl, by linarith⟩ hle,
        down_one_of_ge h ⟨h1, h2, h3, le_rfl, by linarith⟩ (by linarith)]
      congr 1 <;> ring
  f10 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [down_one_of_ge h ⟨le_rfl, h1, h2, h3, hs⟩ (by rw [mul_zero]; positivity), down]
    congr 1 <;> ring
  f11 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    have hb : 0 ≤ (1 - b / 2) * a := mul_nonneg (by linarith) h1
    rw [down, if_pos (by simpa using hb), down]
    have := @IdealGlued.f01 _ _ h ((1 - b / 2) * a) b (c + b / 2 * a)
      ⟨le_rfl, hb, by linarith, by positivity, by linarith⟩
    convert this using 2 <;> ring
  f12 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [down, if_pos (by linarith), down]
    have := @IdealGlued.f02 _ _ h a b c ⟨le_rfl, h1, h2, h3, hs⟩
    convert this using 2 <;> ring
  f21 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [down, down]
    have := @IdealGlued.f11 _ _ h a b c ⟨le_rfl, h1, h2, h3, hs⟩
    convert this using 2 <;> ring
  f22 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [down, down]
    have := @IdealGlued.f12 _ _ h a b c ⟨le_rfl, h1, h2, h3, hs⟩
    convert this using 2 <;> ring

/-- The inverse of the collapse on the tetrahedra of the ideal triangulation. -/
def up (q : Fin 4 → ℝ → ℝ → ℝ → ℝ → A) : Fin 3 → ℝ → ℝ → ℝ → ℝ → A
  | 0, a, b, c, d => if c / 2 * (1 - c) ≤ d then
      q 1 ((a + b) / (1 - c / 2) - b) b c ((d - c / 2 * (1 - c)) / (1 - c / 2))
      else q 0 (a + d) b (2 * d / (1 - c)) (c - 2 * d / (1 - c))
  | 1, a, b, c, d => q 2 a b c d
  | 2, a, b, c, d => if b / 2 * (1 - b) ≤ c + d then
      if a + d ≤ a / (1 - b / 2) then
        q 1 (a / (1 - b / 2) - (a + d)) (a + d) b (1 - b - a / (1 - b / 2))
      else q 3 (a / (1 - b / 2)) b c (a + d - a / (1 - b / 2))
      else q 0 c (a + d) (2 * (c + d) / (1 - b)) (b - 2 * (c + d) / (1 - b))

theorem vertex_eq {q : Fin 4 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q) :
    q 1 0 0 1 0 = q 2 0 0 0 1 := by
  have v0 : Bary 0 1 0 0 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have v1 : Bary 0 0 1 0 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have v2 : Bary 0 0 0 1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  calc q 1 0 0 1 0 = q 3 0 1 0 0 := h.f10 v1
    _ = q 2 1 0 0 0 := (h.f21 v0).symm
    _ = q 1 1 0 0 0 := (h.f12 v0).symm
    _ = q 0 1 0 0 0 := (h.f03 v0).symm
    _ = q 2 0 1 0 0 := h.f02 v0
    _ = q 3 0 0 1 0 := h.f22 v1
    _ = q 1 0 0 0 1 := (h.f10 v2).symm
    _ = q 3 0 0 0 1 := h.f11 v2
    _ = q 2 0 0 0 1 := (h.f22 v2).symm

theorem up_two_of_ge {q : Fin 4 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q) {a b c d : ℝ}
    (hx : Bary a b c d) (hle : b / 2 * (1 - b) ≤ c + d) (hge : a / (1 - b / 2) ≤ a + d) :
    up q 2 a b c d = q 3 (a / (1 - b / 2)) b c (a + d - a / (1 - b / 2)) := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := hx
  rw [up, if_pos hle]
  split_ifs with h'
  · have e := le_antisymm hge h'
    have := @HGlued.f10 _ _ h (a + d) b c ⟨le_rfl, by linarith, h1, h2, by linarith⟩
    rw [e, sub_self]
    convert this using 2
    linarith
  · rfl

theorem up_glued {q : Fin 4 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q) : IdealGlued (up q) where
  f00 {a b c} hx := by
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
      · rw [div_eq_iff hb.ne', sub_mul, div_mul_cancel₀ _ hb.ne']
        linear_combination hs
    · rw [up, if_neg (by linarith), up, if_neg (by linarith)]
      congr 1 <;> ring
  f01 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    have hb : 0 < 1 - b / 2 := by linarith
    rcases le_or_gt (b / 2 * (1 - b)) c with hle | hlt
    · have hac : a / (1 - b / 2) ≤ a + c := by
        rw [div_le_iff₀ hb]
        nlinarith
      rw [up, if_pos hle, up_two_of_ge h ⟨h1, h2, le_rfl, h3, by linarith⟩ (by linarith) hac]
      have := @HGlued.f11 _ _ h (a / (1 - b / 2)) b (a + c - a / (1 - b / 2))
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
      have := @HGlued.f00 _ _ h (a + c) (2 * c / (1 - b)) (b - 2 * c / (1 - b))
        ⟨le_rfl, by linarith, by positivity, by linarith, by linarith⟩
      convert this.symm using 2 <;> ring
  f02 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [up, if_pos (by linarith), up]
    have := @HGlued.f12 _ _ h a b c ⟨le_rfl, h1, h2, h3, hs⟩
    convert this using 2 <;> ring
  f03 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [up, up]
    split_ifs with hle
    · have hc : c * (1 - c) = 0 := le_antisymm (by linarith) (mul_nonneg h3 (by linarith))
      rcases mul_eq_zero.1 hc with rfl | hc
      · have e1 := @HGlued.f03 _ _ h a b 0 ⟨le_rfl, h1, h2, h3, hs⟩
        have e2 := @HGlued.f02 _ _ h a b 0 ⟨le_rfl, h1, h2, h3, hs⟩
        rw [← e2, e1]
        congr 1 <;> ring
      · obtain rfl : c = 1 := by linarith
        obtain rfl : a = 0 := by linarith
        obtain rfl : b = 0 := by linarith
        rw [← vertex_eq h]
        congr 1 <;> norm_num
    · have := @HGlued.f02 _ _ h a b c ⟨le_rfl, h1, h2, h3, hs⟩
      rw [← this]
      congr 1 <;> ring
  f11 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [up_two_of_ge h ⟨le_rfl, h1, h2, h3, hs⟩ (by nlinarith) (by simpa using h3), up,
      h.f21 ⟨le_rfl, h1, h2, h3, hs⟩]
    congr 1 <;> ring
  f12 {a b c} hx := by
    obtain ⟨-, h1, h2, h3, hs⟩ := hx
    rw [up_two_of_ge h ⟨h1, le_rfl, h2, h3, by linarith⟩ (by linarith) (by simpa using h3), up,
      h.f22 ⟨le_rfl, h1, h2, h3, hs⟩]
    congr 1 <;> ring

theorem up_down {r : Fin 3 → ℝ → ℝ → ℝ → ℝ → B} (h : IdealGlued r)
    {q : Fin 4 → ℝ → ℝ → ℝ → ℝ → B} (hq : ∀ {k a b c d}, Bary a b c d → q k a b c d = down r k a b c d)
    {k : Fin 3} {a b c d : ℝ} (hx : Bary a b c d) : up q k a b c d = r k a b c d := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := id hx
  fin_cases k
  · have hc : 0 < 1 - c / 2 := by linarith
    change up q 0 a b c d = r 0 a b c d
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
  · exact hq hx
  · have hb : 0 < 1 - b / 2 := by linarith
    change up q 2 a b c d = r 2 a b c d
    have hA : (1 - b / 2) * (a / (1 - b / 2)) = a := mul_div_cancel₀ _ hb.ne'
    have hA0 : 0 ≤ a / (1 - b / 2) := by positivity
    rcases le_or_gt (b / 2 * (1 - b)) (c + d) with hle | hlt
    · rcases le_or_gt (a + d) (a / (1 - b / 2)) with hle' | hlt'
      · have hA1 : a / (1 - b / 2) ≤ 1 - b := by
          rw [div_le_iff₀ hb]
          linarith
        rw [up, if_pos hle, if_pos hle', hq ⟨by linarith, by linarith, h1, by linarith, by linarith⟩,
          down_one_of_ge h ⟨by linarith, by linarith, h1, by linarith, by linarith⟩ (by linarith)]
        congr 1 <;> linarith
      · rw [up, if_pos hle, if_neg (by linarith), hq ⟨hA0, h1, h2, by linarith, by linarith⟩, down]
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
      have hS : c + (a + d) = 1 - b := by linarith
      rw [up, if_neg (by linarith), hq ⟨h2, by linarith, hC, by linarith, by linarith⟩,
        down_zero_of_ge h ⟨h2, by linarith, hC, by linarith, by linarith⟩
          (by rw [hS]; linarith), hS]
      congr 1 <;> linarith

theorem down_up {q : Fin 4 → ℝ → ℝ → ℝ → ℝ → A} (h : HGlued q)
    {r : Fin 3 → ℝ → ℝ → ℝ → ℝ → A} (hr : ∀ {k a b c d}, Bary a b c d → r k a b c d = up q k a b c d)
    {k : Fin 4} {a b c d : ℝ} (hx : Bary a b c d) (hk : k = 0 → 0 < a + b) :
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
    · have hE : 2 * (a + (b - (a + b) * (1 - c / 2))) / (a + b) = c := by
        rw [div_eq_iff hab.ne']
        ring
      rw [down, if_neg (by linarith), hr ⟨hA0, by linarith, h0, by linarith, by linarith⟩, up, hS]
      rcases eq_or_lt_of_le h3 with rfl | hd
      · rw [if_pos (by linarith), h.f03 ⟨le_rfl, h0, h1, h2, by linarith⟩, add_zero, hA,
          if_pos (by linarith)]
        congr 1 <;> linarith
      · rw [if_neg (by nlinarith), hE]
        congr 1 <;> linarith
  · have hc : 0 < 1 - c / 2 := by linarith
    have hA : (1 - c / 2) * (a + b) / (1 - c / 2) = a + b := mul_div_cancel_left₀ _ hc.ne'
    have hA0 : 0 ≤ (1 - c / 2) * (a + b) := by positivity
    have hD : 0 ≤ c / 2 * (a + b) := by positivity
    have hE : 0 ≤ (1 - c / 2) * d := by positivity
    change down r 1 a b c d = q 1 a b c d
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
  · exact hr hx
  · have hb : 0 < 1 - b / 2 := by linarith
    change down r 3 a b c d = q 3 a b c d
    have hA : (1 - b / 2) * a / (1 - b / 2) = a := mul_div_cancel_left₀ _ hb.ne'
    have hA0 : 0 ≤ (1 - b / 2) * a := by positivity
    have hA1 : 0 ≤ b / 2 * a := by positivity
    have hB : 0 ≤ b / 2 * (1 - b / 2) := by positivity
    rw [down, hr ⟨hA0, h1, h2, by linarith, by linarith⟩,
      up_two_of_ge h ⟨hA0, h1, h2, by linarith, by linarith⟩ (by nlinarith) (by linarith), hA]
    congr 1
    linarith

end FurtherTheory.FiveTwoCollapse

end
