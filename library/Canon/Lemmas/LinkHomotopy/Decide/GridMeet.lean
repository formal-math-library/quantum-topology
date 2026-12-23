/-
Common points of polygons with natural coordinates have rational parameters.
-/
import Canon.Lemmas.LinkHomotopy.Decide.GridStep
import Mathlib.Tactic.LinearCombination

/-!
# Intersections of polygons with natural coordinates

Two segments with integral end points that meet have a common point with rational parameters.
So a family of such polygons fails to be disjoint exactly when a finite test finds a common point.

## Main results

* `LinkHomotopy.exists_rat_of_meet`: the lemma on two segments.
* `LinkHomotopy.exists_meets_iff`: the test.
-/

open Set AffineMap Real

noncomputable section

namespace LinkHomotopy

/-- The points with parameters `a/N` and `b/N` on the segments `v₀v₁` and `w₀w₁` coincide. -/
def MeetsAt (N a b : ℕ) (v₀ v₁ w₀ w₁ : Vertex) : Prop :=
  (N - a) * v₀.1 + a * v₁.1 = (N - b) * w₀.1 + b * w₁.1 ∧
  (N - a) * v₀.2.1 + a * v₁.2.1 = (N - b) * w₀.2.1 + b * w₁.2.1 ∧
  (N - a) * v₀.2.2 + a * v₁.2.2 = (N - b) * w₀.2.2 + b * w₁.2.2

/-- Two different components meet in a point with parameters of denominator `N`. -/
def Meets (N : ℕ) (C : List (List Vertex)) : Prop :=
  N ≠ 0 ∧ ∃ i < C.length, ∃ j < C.length, i ≠ j ∧
    ∃ k < (C.getD i []).length, ∃ l < (C.getD j []).length, ∃ a < N + 1, ∃ b < N + 1,
      MeetsAt N a b ((C.getD i []).getD k 0) ((C.getD i []).getD ((k + 1) % (C.getD i []).length) 0)
        ((C.getD j []).getD l 0) ((C.getD j []).getD ((l + 1) % (C.getD j []).length) 0)

/-- A real number is rational. -/
def IsRat (t : ℝ) : Prop :=
  ∃ p : ℤ, p ≠ 0 ∧ ∃ q : ℤ, t * p = q

/-- An integral system with a nonzero minor has rational solutions. -/
theorem isRat_of_det_ne_zero {p₁ q₁ r₁ p₂ q₂ r₂ : ℤ} {t s : ℝ} (h : p₁ * q₂ - p₂ * q₁ ≠ 0)
    (e₁ : t * p₁ + s * q₁ = r₁) (e₂ : t * p₂ + s * q₂ = r₂) : IsRat t ∧ IsRat s := by
  constructor
  · exact ⟨_, h, r₁ * q₂ - r₂ * q₁, by
      push_cast; linear_combination (q₂ : ℝ) * e₁ - (q₁ : ℝ) * e₂⟩
  · exact ⟨_, h, r₂ * p₁ - r₁ * p₂, by
      push_cast; linear_combination (p₁ : ℝ) * e₂ - (p₂ : ℝ) * e₁⟩

/-- Segments with integral data that meet have a common point with rational parameters. -/
theorem exists_rat_of_meet (p q r : Fin 3 → ℤ) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (h : ∀ i, t * p i + s * q i = r i) :
    ∃ t' ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, IsRat t' ∧ IsRat s' ∧
      ∀ i, t' * p i + s' * q i = r i := by
  by_cases hdet : ∃ i j, p i * q j - p j * q i ≠ 0
  · obtain ⟨i, j, hij⟩ := hdet
    obtain ⟨h1, h2⟩ := isRat_of_det_ne_zero hij (h i) (h j)
    exact ⟨t, ht, s, hs, h1, h2, h⟩
  push Not at hdet
  have one : IsRat 1 := ⟨1, one_ne_zero, 1, by simp⟩
  have zero : IsRat 0 := ⟨1, one_ne_zero, 0, by simp⟩
  -- a parameter is rational as soon as the other one is and its coefficient is nonzero
  have solve_t : ∀ {i : Fin 3} {t' s' : ℝ}, p i ≠ 0 → IsRat s' → t' * p i + s' * q i = r i →
      IsRat t' := fun {i} {t' s'} hp ⟨m, hm, l, hl⟩ e =>
    ⟨p i * m, mul_ne_zero hp hm, r i * m - l * q i, by
      push_cast; linear_combination (m : ℝ) * e - (q i : ℝ) * hl⟩
  have solve_s : ∀ {i : Fin 3} {t' s' : ℝ}, q i ≠ 0 → IsRat t' → t' * p i + s' * q i = r i →
      IsRat s' := fun {i} {t' s'} hq ⟨m, hm, l, hl⟩ e =>
    ⟨q i * m, mul_ne_zero hq hm, r i * m - l * p i, by
      push_cast; linear_combination (m : ℝ) * e - (p i : ℝ) * hl⟩
  by_cases hp : ∀ i, p i = 0
  · have h' : ∀ i, (0 : ℝ) * p i + s * q i = r i := fun i => by simpa [hp i] using h i
    by_cases hq : ∀ i, q i = 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, zero, zero,
        fun i => by simpa [hq i] using h' i⟩
    · push Not at hq
      obtain ⟨i, hi⟩ := hq
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, s, hs, zero, solve_s hi zero (h' i), h'⟩
  push Not at hp
  obtain ⟨k, hk⟩ := hp
  by_cases hq : ∀ i, q i = 0
  · have h' : ∀ i, t * p i + (0 : ℝ) * q i = r i := fun i => by simpa [hq i] using h i
    exact ⟨t, ht, 0, ⟨le_rfl, zero_le_one⟩, solve_t hk zero (h' k), zero, h'⟩
  push Not at hq
  obtain ⟨l, hl⟩ := hq
  -- parallel segments: the solutions form the line `t + μ * s = const`
  have hpk : (p k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  set μ : ℝ := (q k : ℝ) / p k with hμ
  have hqp : ∀ i, (q i : ℝ) = μ * p i := fun i => by
    rw [hμ, div_mul_eq_mul_div, eq_div_iff hpk]
    have : ((p k * q i - p i * q k : ℤ) : ℝ) = 0 := by exact_mod_cast hdet k i
    push_cast at this
    linarith
  have hμ0 : μ ≠ 0 := fun e => hl (Int.cast_eq_zero.1 (by rw [hqp l, e, zero_mul]))
  have line : ∀ {t' s'}, t' + μ * s' = t + μ * s → ∀ i, t' * p i + s' * q i = r i :=
    fun {t' s'} e i => by rw [← h i, hqp i]; linear_combination (p i : ℝ) * e
  by_cases c0 : t + μ * s ∈ Icc (0 : ℝ) 1
  · exact ⟨_, c0, 0, ⟨le_rfl, zero_le_one⟩, solve_t hk zero (line (by ring) k), zero,
      line (by ring)⟩
  by_cases c1 : t + μ * s - μ ∈ Icc (0 : ℝ) 1
  · exact ⟨_, c1, 1, ⟨zero_le_one, le_rfl⟩, solve_t hk one (line (by ring) k), one, line (by ring)⟩
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, (t + μ * s) / μ, ?_, zero,
    solve_s hl zero (line (by field_simp; ring) l), line (by field_simp; ring)⟩
  simp only [mem_Icc, not_and, not_le] at c0 c1
  rcases lt_or_gt_of_ne hμ0 with hneg | hpos
  · constructor
    · refine div_nonneg_of_nonpos ?_ hneg.le
      by_contra hc
      push Not at hc
      nlinarith [c0 hc.le, mul_nonpos_of_nonpos_of_nonneg hneg.le hs.1, ht.2]
    · rw [div_le_one_of_neg hneg]
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonpos_left hs.2 hneg.le
      linarith [ht.1]
  · constructor
    · exact div_nonneg (by nlinarith [ht.1, hs.1]) hpos.le
    · rw [div_le_one hpos]
      by_contra hc
      push Not at hc
      have h1 := c1 (by linarith)
      have := mul_le_mul_of_nonneg_left hs.2 hpos.le
      linarith [ht.2]

/-- A rational parameter in the unit interval is a fraction of natural numbers. -/
theorem IsRat.exists_div {t : ℝ} (h : IsRat t) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ N a : ℕ, N ≠ 0 ∧ a ≤ N ∧ t = a / N := by
  obtain ⟨p, hp, q, e⟩ := h
  have hp' : (0 : ℝ) < (p.natAbs : ℕ) := by exact_mod_cast Int.natAbs_pos.2 hp
  have habs : t * (p.natAbs : ℕ) = (q.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← e, abs_mul,
      abs_of_nonneg ht.1]
  refine ⟨p.natAbs, q.natAbs, Int.natAbs_ne_zero.2 hp, ?_, by rw [← habs]; field_simp⟩
  have h2 : ((q.natAbs : ℕ) : ℝ) ≤ (p.natAbs : ℕ) := habs ▸ mul_le_of_le_one_left hp'.le ht.2
  exact_mod_cast h2

/-- A point of an edge at a rational parameter. -/
theorem lineMap_vec_div {N a : ℕ} (hN : N ≠ 0) (ha : a ≤ N) (v w : Vertex) :
    lineMap (vec v) (vec w) ((a : ℝ) / N) = (N : ℝ)⁻¹ •
      ((((N - a) * v.1 + a * w.1 : ℕ) : ℝ), (((N - a) * v.2.1 + a * w.2.1 : ℕ) : ℝ),
        (((N - a) * v.2.2 + a * w.2.2 : ℕ) : ℝ)) := by
  push_cast [Nat.cast_sub ha]
  simp only [vec, lineMap_apply_module, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- An edge of a polygon consists of values of its curve. -/
theorem exists_gridCurve_lineMap {c : List Vertex} {k : ℕ} (hk : k < c.length) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ θ,
      gridCurve c θ = lineMap (vec (c.getD k 0)) (vec (c.getD ((k + 1) % c.length) 0)) t := by
  have hm : c.length ≠ 0 := by omega
  have hm' : (0 : ℝ) < c.length := by positivity
  have hk1 : (k : ℝ) + 1 ≤ c.length := by exact_mod_cast hk
  refine ⟨(k + t) / c.length * (2 * π), ?_⟩
  rw [gridCurve, closedPoly_mul_two_pi _ hm (by have := ht.1; positivity)
    ((div_le_one hm').2 (by linarith [ht.2])), div_mul_cancel₀ _ hm'.ne',
    polyLine_eq _ hk (by linarith [ht.1]) (by linarith [ht.2]), add_sub_cancel_left,
    Nat.mod_eq_of_lt hk]

/-- **The test for common points.**  Some test finds a common point exactly when two different
components meet. -/
theorem exists_meets_iff {C : List (List Vertex)} (h0 : ∀ i < C.length, (C.getD i []).length ≠ 0) :
    (∃ N, Meets N C) ↔ ∃ i < C.length, ∃ j < C.length, i ≠ j ∧
      ∃ s t, gridCurve (C.getD i []) s = gridCurve (C.getD j []) t := by
  constructor
  · rintro ⟨N, hN, i, hi, j, hj, hij, k, hk, l, hl, a, ha, b, hb, e⟩
    have hN' : (0 : ℝ) < N := by positivity
    have unit : ∀ {c : ℕ}, c < N + 1 → (c : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun hc =>
      ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast Nat.lt_succ_iff.1 hc)⟩
    obtain ⟨s, hs⟩ := exists_gridCurve_lineMap hk (unit ha)
    obtain ⟨t, ht⟩ := exists_gridCurve_lineMap hl (unit hb)
    refine ⟨i, hi, j, hj, hij, s, t, ?_⟩
    obtain ⟨e1, e2, e3⟩ := e
    rw [hs, ht, lineMap_vec_div hN (Nat.lt_succ_iff.1 ha), lineMap_vec_div hN (Nat.lt_succ_iff.1 hb),
      e1, e2, e3]
  · rintro ⟨i, hi, j, hj, hij, s, t, e⟩
    obtain ⟨k, hk, u, hu, hu'⟩ := exists_closedPoly_eq
      (fun k => vec ((C.getD i []).getD k 0)) (h0 i hi) s
    obtain ⟨l, hl, w, hw, hw'⟩ := exists_closedPoly_eq
      (fun k => vec ((C.getD j []).getD k 0)) (h0 j hj) t
    simp only [gridCurve] at e
    rw [hu', hw'] at e
    set v₀ := (C.getD i []).getD k 0
    set v₁ := (C.getD i []).getD ((k + 1) % (C.getD i []).length) 0
    set w₀ := (C.getD j []).getD l 0
    set w₁ := (C.getD j []).getD ((l + 1) % (C.getD j []).length) 0
    simp only [vec, lineMap_apply_module, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    obtain ⟨u', hu'', w', hw'', ru, rw', er⟩ := exists_rat_of_meet
      ![(v₁.1 : ℤ) - v₀.1, (v₁.2.1 : ℤ) - v₀.2.1, (v₁.2.2 : ℤ) - v₀.2.2]
      ![(w₀.1 : ℤ) - w₁.1, (w₀.2.1 : ℤ) - w₁.2.1, (w₀.2.2 : ℤ) - w₁.2.2]
      ![(w₀.1 : ℤ) - v₀.1, (w₀.2.1 : ℤ) - v₀.2.1, (w₀.2.2 : ℤ) - v₀.2.2] hu hw
      (fun c => by fin_cases c <;> simp <;> linarith)
    obtain ⟨N₁, a, hN₁, ha, rfl⟩ := ru.exists_div hu''
    obtain ⟨N₂, b, hN₂, hb, rfl⟩ := rw'.exists_div hw''
    have f1 := er 0
    have f2 := er 1
    have f3 := er 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_sub,
      Int.cast_natCast] at f1 f2 f3
    have ha' : a * N₂ ≤ N₁ * N₂ := Nat.mul_le_mul_right _ ha
    have hb' : N₁ * b ≤ N₁ * N₂ := Nat.mul_le_mul_left _ hb
    have conv : ∀ x₀ x₁ y₀ y₁ : ℕ,
        (a : ℝ) / N₁ * ((x₁ : ℝ) - x₀) + (b : ℝ) / N₂ * ((y₀ : ℝ) - y₁) = (y₀ : ℝ) - x₀ →
        (N₁ * N₂ - a * N₂) * x₀ + a * N₂ * x₁ = (N₁ * N₂ - N₁ * b) * y₀ + N₁ * b * y₁ := by
      intro x₀ x₁ y₀ y₁ h
      field_simp at h
      have h' : (((N₁ * N₂ - a * N₂) * x₀ + a * N₂ * x₁ : ℕ) : ℝ) =
          (((N₁ * N₂ - N₁ * b) * y₀ + N₁ * b * y₁ : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub ha', Nat.cast_sub hb']
        linarith
      exact_mod_cast h'
    exact ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, i, hi, j, hj, hij, k, hk, l, hl, a * N₂,
      Nat.lt_succ_of_le ha', N₁ * b, Nat.lt_succ_of_le hb', conv _ _ _ _ f1, conv _ _ _ _ f2,
      conv _ _ _ _ f3⟩

end LinkHomotopy

end
