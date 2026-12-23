import Canon.Lemmas.Knot.PolygonChain.Linking
import Canon.Published3.Knot.PolygonProjection

/-!
# Regular projections of integer polygons

Some proofs check with integers how the shadows of the edges of a polygonal link meet.  The edges
are those of the polygons whose vertices are multiples by `s > 0` of points `u j i` with integer
coordinates, and the checks agree with the official notions for polygons in space.

## Main results

* `Published3.Links.PolygonProjection.passesOver_iff`: over and under.
* `Published3.Links.PolygonProjection.crossingSign_eq`: the signs of the crossings.
* `Published3.Links.PolygonProjection.inGeneralPosition_iff`: the position of two edges.
* `Published3.Links.PolygonProjection.isRegular_iff`: regular projections.
-/

open Set Diagram Function Knot.PolygonChain

open Diagram.IntPolygon (cross Corner SegmentsApart)

namespace Published3.Links.PolygonProjection

/-- Where the shadows of two edges with different directions meet, the parameters are those found
with integers. -/
theorem eq_crossingParam {e f : Point × Point} (hd : crossingDen e f ≠ 0) {x y : ℝ}
    (h0 : (1 - x) * (e.1.1 : ℝ) + x * e.2.1 = (1 - y) * f.1.1 + y * f.2.1)
    (h1 : (1 - x) * (e.1.2.1 : ℝ) + x * e.2.2.1 = (1 - y) * f.1.2.1 + y * f.2.2.1) :
    x = crossingParam e f ∧ y = crossingParam f e := by
  have hD : (crossingDen e f : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd
  have hD' : (crossingDen f e : ℝ) = -crossingDen e f := by
    simp only [crossingDen, cross]
    push_cast
    ring
  refine ⟨(eq_div_iff hD).2 ?_, (eq_div_iff (by rwa [hD', neg_ne_zero])).2 ?_⟩ <;>
    simp only [crossingDen, crossingNum, cross] <;> push_cast
  · linear_combination ((f.2.2.1 : ℝ) - f.1.2.1) * h0 - ((f.2.1 : ℝ) - f.1.1) * h1
  · linear_combination ((e.1.2.1 : ℝ) - e.2.2.1) * h0 - ((e.1.1 : ℝ) - e.2.1) * h1

/-- Edges with different directions whose shadows meet in an inner point of both cross. -/
theorem crosses_of_shadow_eq {e f : Point × Point} (hd : crossingDen e f ≠ 0) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (h0 : (1 - x) * (e.1.1 : ℝ) + x * e.2.1 = (1 - y) * f.1.1 + y * f.2.1)
    (h1 : (1 - x) * (e.1.2.1 : ℝ) + x * e.2.2.1 = (1 - y) * f.1.2.1 + y * f.2.2.1) :
    Crosses e f := by
  have hD2 : 0 < (crossingDen e f : ℝ) ^ 2 := by positivity
  have c₁ : (cross e.1 e.2 e.1 f.1 : ℝ) = -y * crossingDen e f := by
    simp only [crossingDen, cross]
    push_cast
    linear_combination ((e.2.2.1 : ℝ) - e.1.2.1) * h0 - ((e.2.1 : ℝ) - e.1.1) * h1
  have c₂ : (cross e.1 e.2 e.1 f.2 : ℝ) = (1 - y) * crossingDen e f := by
    simp only [crossingDen, cross]
    push_cast
    linear_combination ((e.2.2.1 : ℝ) - e.1.2.1) * h0 - ((e.2.1 : ℝ) - e.1.1) * h1
  have c₃ : (cross f.1 f.2 f.1 e.1 : ℝ) = x * crossingDen e f := by
    simp only [crossingDen, cross]
    push_cast
    linear_combination ((f.1.2.1 : ℝ) - f.2.2.1) * h0 - ((f.1.1 : ℝ) - f.2.1) * h1
  have c₄ : (cross f.1 f.2 f.1 e.2 : ℝ) = -(1 - x) * crossingDen e f := by
    simp only [crossingDen, cross]
    push_cast
    linear_combination ((f.1.2.1 : ℝ) - f.2.2.1) * h0 - ((f.1.1 : ℝ) - f.2.1) * h1
  constructor <;> rw [← Int.cast_lt_zero (R := ℝ), Int.cast_mul]
  · rw [c₁, c₂]
    nlinarith [mul_pos (mul_pos hy.1 (sub_pos.2 hy.2)) hD2]
  · rw [c₃, c₄]
    nlinarith [mul_pos (mul_pos hx.1 (sub_pos.2 hx.2)) hD2]

/-- Two intervals with integer ends are apart or have a common point. -/
theorem lt_or_exists_param (a b c d : ℤ) : max a b < min c d ∨ max c d < min a b ∨
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, (1 - x) * (a : ℝ) + x * b = (1 - y) * c + y * d := by
  have key : ∀ {p q z : ℝ}, min p q ≤ z → z ≤ max p q →
      ∃ x ∈ Icc (0 : ℝ) 1, (1 - x) * p + x * q = z := by
    intro p q z h₁ h₂
    have : z ∈ segment ℝ p q := by
      rw [segment_eq_uIcc]
      exact ⟨h₁, h₂⟩
    rw [segment_eq_image] at this
    exact this
  by_cases h₁ : max a b < min c d
  · exact .inl h₁
  by_cases h₂ : max c d < min a b
  · exact .inr (.inl h₂)
  have h₁' : min (c : ℝ) d ≤ max (a : ℝ) b := by exact_mod_cast not_lt.1 h₁
  have h₂' : min (a : ℝ) b ≤ max (c : ℝ) d := by exact_mod_cast not_lt.1 h₂
  obtain ⟨x, hx, ex⟩ := key (z := max (min (a : ℝ) b) (min c d)) (le_max_left _ _)
    (max_le min_le_max h₁')
  obtain ⟨y, hy, ey⟩ := key (z := max (min (a : ℝ) b) (min c d)) (le_max_right _ _)
    (max_le h₂' min_le_max)
  exact .inr (.inr ⟨x, hx, y, hy, ex.trans ey.symm⟩)

/-- The shadow of an edge is not a point. -/
def IsSlanted (e : Point × Point) : Prop := e.1.1 ≠ e.2.1 ∨ e.1.2.1 ≠ e.2.2.1

/-- The shadows of two edges without a common point are apart. -/
theorem segmentsApart_of_disjoint {e f : Point × Point} (he : IsSlanted e)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (1 - x) * (e.1.1 : ℝ) + x * e.2.1 = (1 - y) * f.1.1 + y * f.2.1 →
        (1 - x) * (e.1.2.1 : ℝ) + x * e.2.2.1 ≠ (1 - y) * f.1.2.1 + y * f.2.2.1) :
    SegmentsApart e.1 e.2 f.1 f.2 := by
  obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := e
  obtain ⟨⟨c₁, c₂, c₃⟩, d₁, d₂, d₃⟩ := f
  simp only [IsSlanted, SegmentsApart] at he h ⊢
  set α := cross (a₁, a₂, a₃) (b₁, b₂, b₃) (a₁, a₂, a₃) (c₁, c₂, c₃) with hα
  set β := cross (a₁, a₂, a₃) (b₁, b₂, b₃) (a₁, a₂, a₃) (d₁, d₂, d₃) with hβ
  set γ := cross (c₁, c₂, c₃) (d₁, d₂, d₃) (c₁, c₂, c₃) (a₁, a₂, a₃) with hγ
  set δ := cross (c₁, c₂, c₃) (d₁, d₂, d₃) (c₁, c₂, c₃) (b₁, b₂, b₃) with hδ
  simp only [cross] at hα hβ hγ hδ
  by_contra! hne
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hne
  have hαβ : β - α = γ - δ := by rw [hα, hβ, hγ, hδ]; ring
  by_cases hD : β - α = 0
  · have hα0 : α = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · have := n₆ h0
        omega
      · have := n₅ h0
        omega
    have hβ0 : β = 0 := by omega
    have eα : ((b₁ : ℝ) - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁) = 0 := by
      exact_mod_cast hα.symm.trans hα0
    have eβ : ((b₁ : ℝ) - a₁) * (d₂ - a₂) - (b₂ - a₂) * (d₁ - a₁) = 0 := by
      exact_mod_cast hβ.symm.trans hβ0
    rcases he with he | he
    · rcases lt_or_exists_param a₁ b₁ c₁ d₁ with h' | h' | ⟨x, hx, y, hy, h0⟩
      · exact h'.not_ge n₁
      · exact h'.not_ge n₂
      · refine h x hx y hy h0 (mul_left_cancel₀ (sub_ne_zero.2 (Int.cast_injective.ne he.symm) :
          (b₁ : ℝ) - a₁ ≠ 0) ?_)
        linear_combination (b₂ - a₂ : ℝ) * h0 - (1 - y) * eα - y * eβ
    · rcases lt_or_exists_param a₂ b₂ c₂ d₂ with h' | h' | ⟨x, hx, y, hy, h1⟩
      · exact h'.not_ge n₃
      · exact h'.not_ge n₄
      · refine h x hx y hy (mul_left_cancel₀ (sub_ne_zero.2 (Int.cast_injective.ne he.symm) :
          (b₂ : ℝ) - a₂ ≠ 0) ?_) h1
        linear_combination (b₁ - a₁ : ℝ) * h1 + (1 - y) * eα + y * eβ
  · have hD' : (β : ℝ) - α ≠ 0 := by exact_mod_cast hD
    have mem : ∀ p q : ℤ, p - q ≠ 0 → (0 < p → q ≤ 0) → (p < 0 → 0 ≤ q) →
        (p : ℝ) / (p - q) ∈ Icc (0 : ℝ) 1 := by
      intro p q hpq h₁ h₂
      rcases lt_trichotomy p 0 with hp | rfl | hp
      · have hp' : (p : ℝ) < 0 := Int.cast_lt_zero.2 hp
        have hq : (0 : ℝ) ≤ q := Int.cast_nonneg (h₂ hp)
        exact ⟨div_nonneg_of_nonpos hp'.le (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
      · simp
      · have hp' : (0 : ℝ) < p := Int.cast_pos.2 hp
        have hq : (q : ℝ) ≤ 0 := Int.cast_nonpos.2 (h₁ hp)
        exact ⟨div_nonneg hp'.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have eD : (γ : ℝ) - δ = β - α := by exact_mod_cast hαβ.symm
    have eD' : (α : ℝ) - β = -(β - α) := by ring
    refine h _ (mem γ δ (hαβ ▸ hD) n₇ n₈) _ (mem α β (by omega) n₅ n₆) ?_ ?_
    · rw [eD, eD', hα, hβ, hγ] at *
      field_simp
      push_cast
      ring
    · rw [eD, eD', hα, hβ, hγ] at *
      field_simp
      push_cast
      ring

/-- Separated segments have no common point. -/
theorem ne_of_segmentsApart {e f : Point × Point} (h : SegmentsApart e.1 e.2 f.1 f.2) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h0 : (1 - x) * (e.1.1 : ℝ) + x * e.2.1 = (1 - y) * f.1.1 + y * f.2.1) :
    (1 - x) * (e.1.2.1 : ℝ) + x * e.2.2.1 ≠ (1 - y) * f.1.2.1 + y * f.2.2.1 := by
  intro h1
  have hull : ∀ {z a b : ℝ}, z ∈ Icc (0 : ℝ) 1 → 0 < a → 0 < b → 0 < (1 - z) * a + z * b :=
    fun {z a b} hz ha hb => convex_Ioi (0 : ℝ) (mem_Ioi.2 ha) (mem_Ioi.2 hb) (sub_nonneg.2 hz.2)
      hz.1 (sub_add_cancel _ _)
  have box : ∀ {a b c d : ℤ} {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      max a b < min c d → (1 - x) * (a : ℝ) + x * b ≠ (1 - y) * c + y * d := by
    intro a b c d x y hx hy h
    rw [lt_min_iff, max_lt_iff, max_lt_iff] at h
    simp only [← Int.cast_lt (R := ℝ)] at h
    have := hull hx (hull hy (sub_pos.2 h.1.1) (sub_pos.2 h.2.1))
      (hull hy (sub_pos.2 h.1.2) (sub_pos.2 h.2.2))
    intro e
    linarith
  have side : ∀ {e f : Point × Point} {x y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
      (1 - x) * (e.1.1 : ℝ) + x * e.2.1 = (1 - y) * f.1.1 + y * f.2.1 →
      (1 - x) * (e.1.2.1 : ℝ) + x * e.2.2.1 = (1 - y) * f.1.2.1 + y * f.2.2.1 →
      ¬ ((0 < cross e.1 e.2 e.1 f.1 ∧ 0 < cross e.1 e.2 e.1 f.2) ∨
        (cross e.1 e.2 e.1 f.1 < 0 ∧ cross e.1 e.2 e.1 f.2 < 0)) := by
    intro e f x y hy h0 h1 h
    have : (1 - y) * (cross e.1 e.2 e.1 f.1 : ℝ) + y * cross e.1 e.2 e.1 f.2 = 0 := by
      simp only [cross]
      push_cast
      linear_combination ((e.2.2.1 : ℝ) - e.1.2.1) * h0 - ((e.2.1 : ℝ) - e.1.1) * h1
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact (hull hy (Int.cast_pos.2 a) (Int.cast_pos.2 b)).ne' this
    · have := hull hy (neg_pos.2 (Int.cast_lt_zero.2 a)) (neg_pos.2 (Int.cast_lt_zero.2 b))
      linarith
  rcases h with h | h | h | h | h | h | h | h
  exacts [box hx hy h h0, box hy hx h h0.symm, box hx hy h h1, box hy hx h h1.symm,
    side hy h0 h1 (.inl h), side hy h0 h1 (.inr h), side hx h0.symm h1.symm (.inl h),
    side hx h0.symm h1.symm (.inr h)]

/-- Where a path of two edges turns back, the two edges have a common inner point. -/
theorem exists_inner_of_not_corner {a b c : Point} (hab : IsSlanted (a, b))
    (hbc : IsSlanted (b, c)) (h : ¬ Corner (m := 2) ![a, b, c] 0) : cross a b b c = 0 ∧
      ∃ x ∈ Ioo (0 : ℝ) 1, (1 - x) * (a.1 : ℝ) + x * b.1 = (1 - x) * b.1 + x * c.1 ∧
        (1 - x) * (a.2.1 : ℝ) + x * b.2.1 = (1 - x) * b.2.1 + x * c.2.1 := by
  obtain ⟨h₁, h₂⟩ := not_or.1 h
  replace h₁ : cross a b b c = 0 := not_not.1 h₁
  replace h₂ : (b.1 - a.1) * (c.1 - b.1) + (b.2.1 - a.2.1) * (c.2.1 - b.2.1) ≤ 0 := not_lt.1 h₂
  refine ⟨h₁, ?_⟩
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  obtain ⟨c₁, c₂, c₃⟩ := c
  simp only [IsSlanted, cross] at hab hbc h₁ h₂ ⊢
  have pos : ∀ x y z w : ℤ, x ≠ z ∨ y ≠ w → 0 < ((z : ℝ) - x) ^ 2 + ((w : ℝ) - y) ^ 2 := by
    rintro x y z w (h | h)
    · have : (z : ℝ) - x ≠ 0 := sub_ne_zero.2 (Int.cast_injective.ne h.symm)
      positivity
    · have : (w : ℝ) - y ≠ 0 := sub_ne_zero.2 (Int.cast_injective.ne h.symm)
      positivity
  have hN := pos _ _ _ _ hab
  have hN' := pos _ _ _ _ hbc
  have h₁' : ((b₁ : ℝ) - a₁) * (c₂ - b₂) - (b₂ - a₂) * (c₁ - b₁) = 0 := by exact_mod_cast h₁
  have h₂' : ((b₁ : ℝ) - a₁) * (c₁ - b₁) + (b₂ - a₂) * (c₂ - b₂) ≤ 0 := by exact_mod_cast h₂
  set N := ((b₁ : ℝ) - a₁) ^ 2 + (b₂ - a₂) ^ 2 with eN
  set M := ((b₁ : ℝ) - a₁) * (c₁ - b₁) + (b₂ - a₂) * (c₂ - b₂) with eM
  have hM : M < 0 := h₂'.lt_of_ne fun h0 => (mul_pos hN hN').ne' <| by
    linear_combination (((b₁ : ℝ) - a₁) * (c₂ - b₂) - (b₂ - a₂) * (c₁ - b₁)) * h₁' + M * h0
  have hNM : N - M ≠ 0 := by linarith
  refine ⟨N / (N - M), ⟨div_pos hN (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩,
    ?_, ?_⟩
  · field_simp
    linear_combination (b₂ - a₂ : ℝ) * h₁'
  · field_simp
    linear_combination (a₁ - b₁ : ℝ) * h₁'

variable {k : ℕ} {m : Fin k → ℕ} {s : ℝ} {u : (j : Fin k) → Fin (m j + 1) → Point}

/-- **Over and under.** An edge passes over another one exactly when their shadows cross and the
integer test finds the first edge higher. -/
theorem passesOver_iff (hs : 0 < s) (e f : Σ j : Fin k, Fin (m j + 1)) :
    PolygonLink.PassesOver (vertex s u) e f ↔
      Crosses (edgeAt u e) (edgeAt u f) ∧ IsHigher (edgeAt u e) (edgeAt u f) := by
  have hs2 : s ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨hturn, x, hx, y, hy, he, hlt⟩
    rw [polygonTurn_vertex, mul_ne_zero_iff_left hs2, Int.cast_ne_zero] at hturn
    obtain ⟨h0, h1⟩ := (polygonShadow_vertex_eq_iff hs _ _).1 he
    obtain ⟨hx', hy'⟩ := eq_crossingParam hturn h0 h1
    have hc := crosses_of_shadow_eq hturn hx hy h0 h1
    refine ⟨hc, hc.lt_iff_isHigher.1 ?_⟩
    rw [← hx', ← hy']
    rw [(polygonPoint_vertex _).2.2, (polygonPoint_vertex _).2.2] at hlt
    exact lt_of_mul_lt_mul_left hlt hs.le
  · rintro ⟨hc, hh⟩
    refine ⟨?_, _, hc.crossingParam_mem, _, hc.symm.crossingParam_mem,
      (polygonShadow_vertex_eq_iff hs _ _).2 hc.shadow_eq, ?_⟩
    · rw [polygonTurn_vertex, mul_ne_zero_iff_left hs2, Int.cast_ne_zero]
      exact hc.den_ne_zero
    · rw [(polygonPoint_vertex _).2.2, (polygonPoint_vertex _).2.2]
      exact mul_lt_mul_of_pos_left (hc.lt_iff_isHigher.2 hh) hs

/-- **Signs.** The sign of the crossing at which an edge passes over another one is the sign found
with integers. -/
theorem crossingSign_eq (hs : 0 < s) (e f : Σ j : Fin k, Fin (m j + 1)) :
    PolygonLink.crossingSign (vertex s u) e f = overSign (edgeAt u e) (edgeAt u f) := by
  unfold PolygonLink.crossingSign overSign
  by_cases h : Crosses (edgeAt u e) (edgeAt u f) ∧ IsHigher (edgeAt u e) (edgeAt u f)
  · rw [if_pos ((passesOver_iff hs e f).2 h), if_pos h, polygonTurn_vertex]
    have hs2 : 0 < s ^ 2 := by positivity
    rcases lt_or_gt_of_ne h.1.den_ne_zero with hd | hd
    · rw [if_neg hd.not_gt, sign_neg (mul_neg_of_pos_of_neg hs2 (Int.cast_lt_zero.2 hd))]
      rfl
    · rw [if_pos hd, sign_pos (mul_pos hs2 (Int.cast_pos.2 hd))]
      rfl
  · rw [if_neg (mt (passesOver_iff hs e f).1 h), if_neg h]

/-- The position of two edges does not depend on their order. -/
theorem inGeneralPosition_symm {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    {e f : Σ j : Fin k, Fin (m j + 1)} (h : PolygonLink.InGeneralPosition v e f) :
    PolygonLink.InGeneralPosition v f e := by
  intro x hx y hy he
  rcases h y hy x hx he.symm with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · refine .inl ⟨h₂, h₁, fun h0 => h₃ ?_⟩
    simp only [polygonTurn] at h0 ⊢
    linear_combination -h0
  · exact .inr (.inr ⟨h₂, h₁, h₃⟩)
  · exact .inr (.inl ⟨h₂, h₁, h₃⟩)

/-- Consecutive edges in general position do not turn back. -/
theorem follows_of_inGeneralPosition (hs : 0 < s) {e : Σ j : Fin k, Fin (m j + 1)}
    (he : IsSlanted (edgeAt u e)) (hf : IsSlanted (edgeAt u ⟨e.1, e.2 + 1⟩))
    (h : PolygonLink.InGeneralPosition (vertex s u) e ⟨e.1, e.2 + 1⟩) :
    Follows (edgeAt u e) (edgeAt u ⟨e.1, e.2 + 1⟩) := by
  refine ⟨rfl, ?_⟩
  by_contra hc
  obtain ⟨hd, x, hx, h0, h1⟩ := exists_inner_of_not_corner he hf hc
  rcases h x (Ioo_subset_Icc_self hx) x (Ioo_subset_Icc_self hx)
    ((polygonShadow_vertex_eq_iff hs (_, _) (_, _)).2 ⟨h0, h1⟩) with h | h | h
  · refine h.2.2 ?_
    rw [polygonTurn_vertex]
    exact mul_eq_zero_of_right _ (Int.cast_eq_zero.2 hd)
  · exact hx.2.ne h.1
  · exact hx.1.ne' h.1

/-- A common point of the shadows of an edge and of an edge that follows it without turning back is
the common end. -/
theorem eq_one_of_follows {e f : Point × Point} (he : IsSlanted e) (hf : IsSlanted f)
    (h : Follows e f) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h0 : (1 - x) * (e.1.1 : ℝ) + x * e.2.1 = (1 - y) * f.1.1 + y * f.2.1)
    (h1 : (1 - x) * (e.1.2.1 : ℝ) + x * e.2.2.1 = (1 - y) * f.1.2.1 + y * f.2.2.1) :
    x = 1 ∧ y = 0 := by
  obtain ⟨hef, hc⟩ := h
  rcases hx.2.lt_or_eq with hx' | rfl
  · rw [← hef] at h0 h1
    exact (hc.not_eq he ⟨hx.1, hx'⟩ hy.1 h0 h1).elim
  · refine ⟨rfl, ?_⟩
    rw [hef] at h0 h1
    rcases hf with hf | hf
    · exact (mul_eq_zero.1 (by linear_combination -h0 :
        y * ((f.2.1 : ℝ) - f.1.1) = 0)).resolve_right
          (sub_ne_zero.2 (Int.cast_injective.ne hf.symm))
    · exact (mul_eq_zero.1 (by linear_combination -h1 :
        y * ((f.2.2.1 : ℝ) - f.1.2.1) = 0)).resolve_right
          (sub_ne_zero.2 (Int.cast_injective.ne hf.symm))

/-- **The position of two edges.** Let the vertices of the polygons be different points, and let the
shadows of two edges not be points.  Then the two edges are in general position exactly when they
pass the integer test. -/
theorem inGeneralPosition_iff (hs : 0 < s)
    (hu : Injective fun p : Σ j : Fin k, Fin (m j + 1) => u p.1 p.2)
    {e f : Σ j : Fin k, Fin (m j + 1)} (he : IsSlanted (edgeAt u e)) (hf : IsSlanted (edgeAt u f)) :
    PolygonLink.InGeneralPosition (vertex s u) e f ↔ Meets (edgeAt u e) (edgeAt u f) := by
  have hs2 : s ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    by_cases hdisj : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        polygonShadow (polygonPoint (vertex s u) (e, x)) ≠
          polygonShadow (polygonPoint (vertex s u) (f, y))
    · exact .inl (segmentsApart_of_disjoint he fun x hx y hy h0 h1 =>
        hdisj x hx y hy ((polygonShadow_vertex_eq_iff hs (_, _) (_, _)).2 ⟨h0, h1⟩))
    · push Not at hdisj
      obtain ⟨x, hx, y, hy, hxy⟩ := hdisj
      rcases h x hx y hy hxy with ⟨hx, hy, hD⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · rw [polygonTurn_vertex, mul_ne_zero_iff_left hs2, Int.cast_ne_zero] at hD
        obtain ⟨h0, h1⟩ := (polygonShadow_vertex_eq_iff hs _ _).1 hxy
        exact .inr (.inr (.inr (crosses_of_shadow_eq hD hx hy h0 h1)))
      · exact .inr (.inl (follows_of_inGeneralPosition hs he hf h))
      · exact .inr (.inr (.inl (follows_of_inGeneralPosition hs hf he (inGeneralPosition_symm h))))
  · intro h x hx y hy hxy
    obtain ⟨h0, h1⟩ := (polygonShadow_vertex_eq_iff hs _ _).1 hxy
    rcases h with h | h | h | h
    · exact (ne_of_segmentsApart h hx hy h0 h1).elim
    · obtain ⟨rfl, rfl⟩ := eq_one_of_follows he hf h hx hy h0 h1
      exact .inr (.inl ⟨rfl, rfl, (hu (a₁ := ⟨e.1, e.2 + 1⟩) h.1).symm⟩)
    · obtain ⟨rfl, rfl⟩ := eq_one_of_follows hf he h hy hx h0.symm h1.symm
      exact .inr (.inr ⟨rfl, rfl, (hu (a₁ := ⟨f.1, f.2 + 1⟩) h.1).symm⟩)
    · obtain ⟨(hx' : x = _), (hy' : y = _)⟩ := eq_crossingParam h.den_ne_zero h0 h1
      refine .inl ⟨hx' ▸ h.crossingParam_mem, hy' ▸ h.symm.crossingParam_mem, ?_⟩
      rw [polygonTurn_vertex, mul_ne_zero_iff_left hs2, Int.cast_ne_zero]
      exact h.den_ne_zero

/-- The edges of the polygons, as a list. -/
theorem mem_allEdges_ofFn {e : Point × Point} :
    e ∈ allEdges (List.ofFn fun j => List.ofFn (u j)) ↔ ∃ a, edgeAt u a = e := by
  simp only [allEdges, List.mem_flatMap, List.mem_ofFn, exists_exists_eq_and,
    edgesOf_ofFn, Sigma.exists]
  rfl

/-- The edges of polygons with different vertices are different. -/
theorem nodup_allEdges_ofFn (hu : Injective fun p : Σ j : Fin k, Fin (m j + 1) => u p.1 p.2) :
    (allEdges (List.ofFn fun j => List.ofFn (u j))).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    rw [edgesOf_ofFn, List.nodup_ofFn]
    intro a b hab
    simpa using hu (a₁ := ⟨j, a⟩) (a₂ := ⟨j, b⟩) (congrArg Prod.fst hab)
  · intro e he hf
    rw [edgesOf_ofFn, List.mem_ofFn] at he hf
    obtain ⟨a, rfl⟩ := he
    obtain ⟨b, hb⟩ := hf
    exact hij.ne' (congrArg Sigma.fst (hu (a₁ := ⟨j, b⟩) (a₂ := ⟨i, a⟩) (congrArg Prod.fst hb)))

/-- Two places of a regular projection over one point. -/
theorem of_isRegular {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : PolygonLink.IsRegular v) {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) (hq : q.2 ∈ Ico (0 : ℝ) 1) (hne : p ≠ q)
    (he : polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q)) :
    p.2 ≠ 0 ∧ q.2 ≠ 0 ∧ polygonTurn v p.1 q.1 ≠ 0 ∧ ∀ r, r.2 ∈ Ico (0 : ℝ) 1 →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v r) → r = p ∨ r = q := by
  obtain ⟨p', q', hpq, hp', hq', hd⟩ := h.2 _ ⟨p, ⟨hp, rfl⟩, q, ⟨hq, he.symm⟩, hne⟩
  have hmem : ∀ r, r.2 ∈ Ico (0 : ℝ) 1 →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v r) → r = p' ∨ r = q' :=
    fun r hr hr' => (Set.ext_iff.1 hpq r).1 ⟨hr, hr'.symm⟩
  rcases hmem p hp rfl with rfl | rfl <;> rcases hmem q hq he with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨hp', hq', hd, hmem⟩
  · refine ⟨hq', hp', fun h0 => hd ?_, fun r hr hr' => (hmem r hr hr').symm⟩
    simp only [polygonTurn] at h0 ⊢
    linear_combination -h0
  · exact (hne rfl).elim

/-- The end of an edge is the start of the next one. -/
theorem polygonPoint_one (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (e : Σ j : Fin k, Fin (m j + 1)) :
    polygonPoint v (e, 1) = polygonPoint v (⟨e.1, e.2 + 1⟩, 0) := by
  rw [polygonPoint_eq, polygonPoint_eq]
  simp

/-- Two different edges of a regular projection are in general position. -/
theorem inGeneralPosition_of_isRegular
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : PolygonLink.IsRegular v)
    {e f : Σ j : Fin k, Fin (m j + 1)} (hef : e ≠ f) : PolygonLink.InGeneralPosition v e f := by
  have start : ∀ {p : (Σ j : Fin k, Fin (m j + 1)) × ℝ} {a : Σ j : Fin k, Fin (m j + 1)},
      p.2 ∈ Ico (0 : ℝ) 1 →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v (a, 0)) →
        p = (a, 0) := fun {p a} hp hpa => by
    by_contra hne
    exact (of_isRegular h hp ⟨le_rfl, one_pos⟩ hne hpa).2.1 rfl
  intro x hx y hy hxy
  rcases hx.2.lt_or_eq with hx' | rfl <;> rcases hy.2.lt_or_eq with hy' | rfl
  · obtain ⟨h₁, h₂, h₃, -⟩ := of_isRegular h (p := (e, x)) (q := (f, y)) ⟨hx.1, hx'⟩ ⟨hy.1, hy'⟩
      (fun h' => hef (congrArg Prod.fst h')) hxy
    exact .inl ⟨⟨hx.1.lt_of_ne' h₁, hx'⟩, ⟨hy.1.lt_of_ne' h₂, hy'⟩, h₃⟩
  · rw [polygonPoint_one] at hxy
    have := start ⟨hx.1, hx'⟩ hxy
    exact .inr (.inr ⟨congrArg Prod.snd this, rfl, congrArg Prod.fst this⟩)
  · rw [polygonPoint_one] at hxy
    have := start ⟨hy.1, hy'⟩ hxy.symm
    exact .inr (.inl ⟨rfl, congrArg Prod.snd this, congrArg Prod.fst this⟩)
  · rw [polygonPoint_one, polygonPoint_one] at hxy
    have := congrArg Prod.fst (start ⟨le_rfl, one_pos⟩ hxy)
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨(rfl : e₁ = f₁), h'⟩ := Sigma.mk.inj_iff.1 this
    exact (hef (congrArg (Sigma.mk e₁) (add_right_cancel (eq_of_heq h')))).elim

/-- **Regular projections.** The projection of the polygons is regular exactly when their vertices
are different points and the integer test is passed. -/
theorem isRegular_iff (hs : 0 < s) : PolygonLink.IsRegular (vertex s u) ↔
    Injective (fun p : Σ j : Fin k, Fin (m j + 1) => u p.1 p.2) ∧
      IsGeneric (List.ofFn fun j => List.ofFn (u j)) := by
  have hshadow : ∀ {a b : Σ j : Fin k, Fin (m j + 1)}, Crosses (edgeAt u a) (edgeAt u b) →
      polygonShadow (polygonPoint (vertex s u) (a, crossingParam (edgeAt u a) (edgeAt u b))) =
        polygonShadow (polygonPoint (vertex s u) (b, crossingParam (edgeAt u b) (edgeAt u a))) :=
    fun h => (polygonShadow_vertex_eq_iff hs (_, _) (_, _)).2 h.shadow_eq
  have hself : ∀ a : Σ j : Fin k, Fin (m j + 1), ¬ Crosses (edgeAt u a) (edgeAt u a) := fun a h =>
    h.den_ne_zero (by simp only [crossingDen, cross]; ring)
  constructor
  · intro h
    have hu : Injective fun p : Σ j : Fin k, Fin (m j + 1) => u p.1 p.2 := by
      intro a b hab
      by_contra hne
      refine (of_isRegular h (p := (a, 0)) (q := (b, 0)) ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩
        (fun h' => hne (congrArg Prod.fst h')) ?_).1 rfl
      have hab' : vertex s u a.1 a.2 = vertex s u b.1 b.2 := congrArg (point s) hab
      rw [polygonPoint_eq, polygonPoint_eq]
      simp [hab']
    have hslant : ∀ a, IsSlanted (edgeAt u a) := by
      intro a
      by_contra hn
      obtain ⟨h₁, h₂⟩ := not_or.1 hn
      refine (of_isRegular h (p := (a, 0)) (q := (a, 1 / 2)) ⟨le_rfl, one_pos⟩ (by norm_num)
        (fun h' => by simpa using congrArg Prod.snd h') ?_).1 rfl
      rw [polygonShadow_vertex_eq_iff hs, not_not.1 h₁, not_not.1 h₂]
      constructor <;> ring
    refine ⟨hu, fun e he => ?_, fun e he f hf => ?_, fun e he => ?_⟩
    · obtain ⟨a, rfl⟩ := mem_allEdges_ofFn.1 he
      exact hslant a
    · obtain ⟨a, rfl⟩ := mem_allEdges_ofFn.1 he
      obtain ⟨b, rfl⟩ := mem_allEdges_ofFn.1 hf
      rcases eq_or_ne b a with rfl | hne
      · exact .inl rfl
      · exact .inr ((inGeneralPosition_iff hs hu (hslant a) (hslant b)).1
          (inGeneralPosition_of_isRegular h hne.symm))
    · obtain ⟨a, rfl⟩ := mem_allEdges_ofFn.1 he
      refine ((nodup_allEdges_ofFn hu).filter _).pairwise_of_forall_ne fun e he f hf hef heq => ?_
      rw [List.mem_filter, mem_allEdges_ofFn, decide_eq_true_iff] at he hf
      obtain ⟨⟨b, rfl⟩, hb⟩ := he
      obtain ⟨⟨c, rfl⟩, hc⟩ := hf
      have hpar : crossingParam (edgeAt u a) (edgeAt u c) =
          crossingParam (edgeAt u a) (edgeAt u b) :=
        (div_eq_div_iff (Int.cast_ne_zero.2 hc.den_ne_zero) (Int.cast_ne_zero.2 hb.den_ne_zero)).2
          (by exact_mod_cast heq.symm)
      have hne : ∀ {d}, Crosses (edgeAt u a) (edgeAt u d) → a ≠ d := fun hd h' => by
        subst h'
        exact hself a hd
      rcases (of_isRegular h (p := (a, crossingParam (edgeAt u a) (edgeAt u b)))
        (q := (b, crossingParam (edgeAt u b) (edgeAt u a)))
        (Ioo_subset_Ico_self hb.crossingParam_mem) (Ioo_subset_Ico_self hb.symm.crossingParam_mem)
        (fun h' => hne hb (congrArg Prod.fst h')) (hshadow hb)).2.2.2
        (c, crossingParam (edgeAt u c) (edgeAt u a))
        (Ioo_subset_Ico_self hc.symm.crossingParam_mem) (hpar ▸ hshadow hc) with h' | h'
      · exact hne hc (congrArg Prod.fst h').symm
      · exact hef (congrArg (edgeAt u) (congrArg Prod.fst h').symm)
  · rintro ⟨hu, hhor, hmeet, hdist⟩
    have hmem : ∀ a, edgeAt u a ∈ allEdges (List.ofFn fun j => List.ofFn (u j)) := fun a =>
      mem_allEdges_ofFn.2 ⟨a, rfl⟩
    have hinj : Injective (edgeAt u) := fun a b h => hu (congrArg Prod.fst h)
    have key : ∀ {x : ℝ × ℝ} {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ},
        p ∈ PolygonLink.placesOver (vertex s u) x → q ∈ PolygonLink.placesOver (vertex s u) x →
        p ≠ q → p.1 ≠ q.1 ∧ Crosses (edgeAt u p.1) (edgeAt u q.1) ∧
          p.2 = crossingParam (edgeAt u p.1) (edgeAt u q.1) := fun hp hq hne =>
      eq_crossingParam_of_shadow hs (fun a => hhor _ (hmem a)) (fun a b hab =>
        (hmeet _ (hmem a) _ (hmem b)).resolve_left fun e => hab (hinj e.symm)) hp.1 hq.1 hne
        (hp.2.trans hq.2.symm)
    refine ⟨(finite_range fun ab : (Σ j : Fin k, Fin (m j + 1)) × (Σ j : Fin k, Fin (m j + 1)) =>
      polygonShadow (polygonPoint (vertex s u)
        (ab.1, crossingParam (edgeAt u ab.1) (edgeAt u ab.2)))).subset ?_, ?_⟩
    · rintro x ⟨p, hp, q, hq, hne⟩
      refine ⟨(p.1, q.1), ?_⟩
      dsimp only
      rw [← (key hp hq hne).2.2]
      exact hp.2
    · rintro x ⟨p, hp, q, hq, hne⟩
      obtain ⟨hpq, hc, hpar⟩ := key hp hq hne
      refine ⟨p, q, Set.ext fun r => ⟨fun hr => ?_, ?_⟩, hpar ▸ hc.crossingParam_mem.1.ne',
        (key hq hp hne.symm).2.2 ▸ hc.symm.crossingParam_mem.1.ne', ?_⟩
      · by_contra hr'
        obtain ⟨h₁, h₂⟩ := not_or.1 hr'
        obtain ⟨-, hc', hpar'⟩ := key hp hr (Ne.symm h₁)
        have : Std.Symm fun f g => crossingNum (edgeAt u p.1) f * crossingDen (edgeAt u p.1) g ≠
            crossingNum (edgeAt u p.1) g * crossingDen (edgeAt u p.1) f := ⟨fun _ _ h => h.symm⟩
        refine (hdist _ (hmem p.1)).forall (List.mem_filter.2 ⟨hmem q.1, decide_eq_true hc⟩)
          (List.mem_filter.2 ⟨hmem r.1, decide_eq_true hc'⟩)
          (hinj.ne (key hq hr (Ne.symm h₂)).1) ?_
        exact_mod_cast (div_eq_div_iff (Int.cast_ne_zero.2 hc.den_ne_zero)
          (Int.cast_ne_zero.2 hc'.den_ne_zero)).1 (hpar.symm.trans hpar')
      · rintro (rfl | rfl)
        exacts [hp, hq]
      · rw [polygonTurn_vertex, mul_ne_zero_iff_left (by positivity), Int.cast_ne_zero]
        exact hc.den_ne_zero

end Published3.Links.PolygonProjection
