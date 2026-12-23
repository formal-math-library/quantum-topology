/-
The square inscribed in the circle, run through by the angle.
-/
import Canon.Lemmas.Knot.Polygon.Move
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The angle along the inscribed square

A path around the square inscribed in the unit circle of the plane `z = 0` has a piecewise linear
angle, a quarter turn on each edge.  The bilinear inequalities of this file compare the points
and edges of the square with the points of the circle at nearby angles.

## Main results

* `Knot.Realises.exists_square_angle`: the angle of a realisation of the square.
-/

open PolyLink Real

noncomputable section

namespace Kirby.DualHandles

/-- The point of the unit circle of the plane `z = 0` at angle `φ`. -/
def circlePt (φ : ℝ) : R3 := !₂[cos φ, sin φ, 0]

@[simp] theorem circlePt_zero (φ : ℝ) : circlePt φ 0 = cos φ := by simp [circlePt]

@[simp] theorem circlePt_one (φ : ℝ) : circlePt φ 1 = sin φ := by simp [circlePt]

@[simp] theorem circlePt_two (φ : ℝ) : circlePt φ 2 = 0 := by simp [circlePt]

/-- The planar inner product. -/
def dot2 (p q : R3) : ℝ := p 0 * q 0 + p 1 * q 1

/-- On a quarter the sum of cosine and sine is at least one. -/
theorem one_le_cos_add_sin {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    1 ≤ cos (u * (π / 2)) + sin (u * (π / 2)) := by
  have h0 : 0 ≤ u * (π / 2) := mul_nonneg hu.1 (by positivity)
  have h1 : u * (π / 2) ≤ π / 2 := mul_le_of_le_one_left (by positivity) hu.2
  have e : 2 / π * (u * (π / 2)) = u := by field_simp
  have hs := Real.mul_le_sin h0 h1
  have hc := Real.one_sub_mul_le_cos h0 h1
  rw [e] at hs hc
  linarith

/-- A point of an edge of the square pairs with the direction at its angle to at least one half. -/
theorem half_le_edge_dot {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    1 / 2 ≤ (1 - u) * cos (u * (π / 2)) + u * sin (u * (π / 2)) := by
  have h0 : 0 ≤ u * (π / 2) := mul_nonneg hu.1 (by positivity)
  have h1 : u * (π / 2) ≤ π / 2 := mul_le_of_le_one_left (by positivity) hu.2
  have e : 2 / π * (u * (π / 2)) = u := by field_simp
  have hs := mul_le_mul_of_nonneg_left (Real.mul_le_sin h0 h1) hu.1
  have hc := mul_le_mul_of_nonneg_left (Real.one_sub_mul_le_cos h0 h1) (sub_nonneg.2 hu.2)
  rw [e] at hs hc
  nlinarith [sq_nonneg (2 * u - 1)]

/-- The point of the edge from the vertex at angle `α` with parameter `u`. -/
def edgePt (α u : ℝ) : R3 := circlePt α + u • (circlePt (α + π / 2) - circlePt α)

/-- The direction of an edge of the square. -/
def edgeDir (α : ℝ) : R3 := circlePt (α + π / 2) - circlePt α

theorem cross2_edgePt_edgeDir (α u : ℝ) : cross2 (edgePt α u) (edgeDir α) = 1 := by
  simp only [cross2, edgePt, edgeDir, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, circlePt_zero, circlePt_one, cos_add_pi_div_two, sin_add_pi_div_two]
  linear_combination sin_sq_add_cos_sq α

/-- A point of an edge pairs with the circle at a nearby angle positively. -/
theorem le_dot2_edgePt (α φ : ℝ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    1 / 2 - |φ - (α + u * (π / 2))| ≤ dot2 (edgePt α u) (circlePt φ) := by
  have e : dot2 (edgePt α u) (circlePt φ) = (1 - u) * cos (φ - α) + u * sin (φ - α) := by
    simp only [dot2, edgePt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      circlePt_zero, circlePt_one, cos_add_pi_div_two, sin_add_pi_div_two, cos_sub, sin_sub]
    ring
  rw [e]
  have hc := (abs_le.1 (Real.abs_cos_sub_cos_le (x := φ - α) (y := u * (π / 2)))).1
  have hs := (abs_le.1 (Real.abs_sin_sub_sin_le (x := φ - α) (y := u * (π / 2)))).1
  rw [show φ - α - u * (π / 2) = φ - (α + u * (π / 2)) by ring] at hc hs
  have := half_le_edge_dot hu
  nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hu.2), mul_le_mul_of_nonneg_left hs hu.1]

/-- The circle at a nearby angle is beyond the line of an edge. -/
theorem le_cross2_circlePt_edgeDir (α φ : ℝ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    1 - 2 * |φ - (α + u * (π / 2))| ≤ cross2 (circlePt φ) (edgeDir α) := by
  have e : cross2 (circlePt φ) (edgeDir α) = cos (φ - α) + sin (φ - α) := by
    simp only [cross2, edgeDir, PiLp.sub_apply, circlePt_zero, circlePt_one,
      cos_add_pi_div_two, sin_add_pi_div_two, cos_sub, sin_sub]
    ring
  rw [e]
  have hc := (abs_le.1 (Real.abs_cos_sub_cos_le (x := φ - α) (y := u * (π / 2)))).1
  have hs := (abs_le.1 (Real.abs_sin_sub_sin_le (x := φ - α) (y := u * (π / 2)))).1
  rw [show φ - α - u * (π / 2) = φ - (α + u * (π / 2)) by ring] at hc hs
  linarith [one_le_cos_add_sin hu]

end Kirby.DualHandles

namespace Knot.Realises

open Kirby.DualHandles

variable {n : ℕ} {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- The next break point after one at a vertex is at the next vertex, if the vertices are
distinct. -/
theorem exists_gap_of_edge (h : Realises P B γ q) {i : Fin n} {e : R3 × R3}
    (hu : ∀ f ∈ edgeList (P i), f.1 = e.1 → f.2 = e.2) {x : ℝ} (hx : x ∈ B i)
    (hv : q i x = e.1) : ∃ y, IsGap (B i) x y ∧ q i y = e.2 := by
  obtain ⟨a, b, hg, ha, hb⟩ := (h.breaks i).exists_gap x
  have hax : a = x := by
    rcases ha.eq_or_lt with h1 | h1
    · exact h1
    · exact (hg.notMem hx h1 hb).elim
  subst hax
  exact ⟨b, hg, hu _ (h.mem_edge i a b hg) hv⟩

/-- **The angle along the square.**  If the component `i` is the square inscribed in the circle,
its path has a piecewise linear angle that increases by a quarter turn on each edge. -/
theorem exists_square_angle (h : Realises P B γ q) {i : Fin n}
    (hP : P i = [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)]) :
    ∃ θ : ℝ → ℝ, IsPLPath (B i) γ θ ∧ (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧
      ∀ a b, IsGap (B i) a b → θ b = θ a + π / 2 ∧
        q i a = circlePt (θ a) ∧ q i b = circlePt (θ a + π / 2) := by
  have hπ := Real.pi_pos
  -- the four edges
  have hedges : edgeList (P i) =
      [(circlePt 0, circlePt (π / 2)), (circlePt (π / 2), circlePt π),
        (circlePt π, circlePt (3 * π / 2)), (circlePt (3 * π / 2), circlePt 0)] := by
    rw [hP]
    rfl
  have hne : ∀ {φ ψ : ℝ}, circlePt φ = circlePt ψ → cos φ = cos ψ ∧ sin φ = sin ψ := fun h =>
    ⟨by simpa using congrArg (fun p : R3 => p 0) h, by simpa using congrArg (fun p : R3 => p 1) h⟩
  have hc : cos (3 * π / 2) = 0 ∧ sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π + π / 2 by ring, cos_add_pi_div_two, sin_add_pi_div_two]
    simp
  have huniq : ∀ e ∈ edgeList (P i), ∀ f ∈ edgeList (P i), f.1 = e.1 → f.2 = e.2 := by
    intro e he f hf hfe
    rw [hedges] at he hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
    rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | (obtain ⟨h1, h2⟩ := hne hfe; simp [hc.1, hc.2] at h1 h2) <;> linarith
  obtain ⟨b₀, y₀, hg₀, hq₀, -⟩ := h.edge_mem i (circlePt 0, circlePt (π / 2)) (by simp [hedges])
  obtain ⟨b₁, hg1, hq1⟩ := h.exists_gap_of_edge (e := (circlePt 0, circlePt (π / 2)))
    (huniq _ (by simp [hedges])) hg₀.1 hq₀
  obtain ⟨b₂, hg2, hq2⟩ := h.exists_gap_of_edge (e := (circlePt (π / 2), circlePt π))
    (huniq _ (by simp [hedges])) hg1.2.1 hq1
  obtain ⟨b₃, hg3, hq3⟩ := h.exists_gap_of_edge (e := (circlePt π, circlePt (3 * π / 2)))
    (huniq _ (by simp [hedges])) hg2.2.1 hq2
  obtain ⟨b₄, hg4, hq4⟩ := h.exists_gap_of_edge (e := (circlePt (3 * π / 2), circlePt 0))
    (huniq _ (by simp [hedges])) hg3.2.1 hq3
  have hB := h.breaks i
  have l1 := hg1.2.2.1
  have l2 := hg2.2.2.1
  have l3 := hg3.2.2.1
  have l4 := hg4.2.2.1
  -- once around
  have hper : b₄ = b₀ + 2 * π := by
    obtain ⟨m, hm⟩ := h.inj_breaks i b₄ b₀ hg4.2.1 hg₀.1 (hq4.trans hq₀.symm)
    have hm0 : 0 < m := by
      by_contra hcon
      push Not at hcon
      have : (m : ℝ) ≤ 0 := by exact_mod_cast hcon
      nlinarith [mul_nonpos_of_nonpos_of_nonneg this (by positivity : (0 : ℝ) ≤ 2 * π)]
    by_contra hne4
    have hlt : b₀ + 2 * π < b₄ := by
      rcases lt_trichotomy (b₀ + 2 * π) b₄ with h1 | h1 | h1
      · exact h1
      · exact absurd h1.symm hne4
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith
    have hmem : b₀ + 2 * π ∈ B i := hB.add_mem _ hg₀.1
    have hval : q i (b₀ + 2 * π) = circlePt 0 := (h.periodic i b₀).trans hq₀
    rcases lt_trichotomy (b₀ + 2 * π) b₁ with h1 | h1 | h1
    · exact hg1.notMem hmem (by linarith) h1
    · rw [h1, hq1] at hval; simpa using (hne hval).1
    rcases lt_trichotomy (b₀ + 2 * π) b₂ with h2 | h2 | h2
    · exact hg2.notMem hmem h1 h2
    · rw [h2, hq2] at hval; have := (hne hval).1; simp at this; linarith
    rcases lt_trichotomy (b₀ + 2 * π) b₃ with h3 | h3 | h3
    · exact hg3.notMem hmem h2 h3
    · rw [h3, hq3] at hval; simpa [hc.1] using (hne hval).1
    exact hg4.notMem hmem h3 hlt
  rw [hper] at hg4
  -- every gap is a translate of one of the four
  have hgap : ∀ a b, IsGap (B i) a b → ∃ m : ℤ,
      (a = b₀ + m * (2 * π) ∧ b = b₁ + m * (2 * π)) ∨
      (a = b₁ + m * (2 * π) ∧ b = b₂ + m * (2 * π)) ∨
      (a = b₂ + m * (2 * π) ∧ b = b₃ + m * (2 * π)) ∨
      (a = b₃ + m * (2 * π) ∧ b = b₀ + 2 * π + m * (2 * π)) := by
    intro a b hg
    obtain ⟨m, hm⟩ : ∃ m : ℤ, a - m * (2 * π) ∈ Set.Ico b₀ (b₀ + 2 * π) := by
      refine ⟨toIcoDiv Real.two_pi_pos b₀ a, ?_⟩
      rw [← zsmul_eq_mul]
      exact sub_toIcoDiv_zsmul_mem_Ico _ _ _
    obtain ⟨h0, h5⟩ := hm
    have hg' := hg.shift hB (-m)
    push_cast at hg'
    rw [neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hg'
    refine ⟨m, ?_⟩
    have key : ∀ c d, IsGap (B i) c d → c ≤ a - m * (2 * π) → a - m * (2 * π) < d →
        a = c + m * (2 * π) ∧ b = d + m * (2 * π) := by
      intro c d hcd h1 h2
      rcases h1.eq_or_lt with h1 | h1
      · subst h1
        exact ⟨by ring, by rw [← hg'.eq_of_left hcd]; ring⟩
      · exact (hcd.notMem hg'.1 h1 h2).elim
    by_cases h1 : a - m * (2 * π) < b₁
    · exact Or.inl (key _ _ hg1 h0 h1)
    by_cases h2 : a - m * (2 * π) < b₂
    · exact Or.inr (Or.inl (key _ _ hg2 (not_lt.1 h1) h2))
    by_cases h3 : a - m * (2 * π) < b₃
    · exact Or.inr (Or.inr (Or.inl (key _ _ hg3 (not_lt.1 h2) h3)))
    · exact Or.inr (Or.inr (Or.inr (key _ _ hg4 (not_lt.1 h3) h5)))
  -- the angle less the parameter, at the vertices
  classical
  let f : ℝ → ℝ := fun x =>
    if q i x = circlePt 0 then -b₀ else if q i x = circlePt (π / 2) then π / 2 - b₁
    else if q i x = circlePt π then π - b₂ else 3 * π / 2 - b₃
  have hf : Function.Periodic f (2 * π) := fun x => by simp only [f, h.periodic i x]
  obtain ⟨τ, hτper, hτB, hτpl⟩ := hB.exists_interpolation f hf
  have hq : ∀ x (m : ℤ), q i (x + m * (2 * π)) = q i x := fun x m => (h.periodic i).int_mul m x
  have hcp : ∀ φ (m : ℤ), circlePt (φ + m * (2 * π)) = circlePt φ := fun φ m => by
    simp [circlePt, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  refine ⟨fun t => τ t + t, ⟨hτpl.1, fun a b hab hfree x hx => ?_⟩,
    fun t => by simp only [hτper t]; ring, fun a b hg => ?_⟩
  · have h1 := hτpl.2 a b hab hfree x hx
    simp only [smul_eq_mul] at h1 ⊢
    rw [h1]
    have hba := (sub_pos.2 hab).ne'
    field_simp
    ring
  · simp only
    rw [hτB a hg.1, hτB b hg.2.1]
    have n10 : circlePt (π / 2) ≠ circlePt 0 := fun e => by simpa using (hne e).1
    have n20 : circlePt π ≠ circlePt 0 := fun e => by have := (hne e).1; simp at this; linarith
    have n21 : circlePt π ≠ circlePt (π / 2) := fun e => by simpa using (hne e).1
    have n30 : circlePt (3 * π / 2) ≠ circlePt 0 := fun e => by simpa [hc.1] using (hne e).1
    have n31 : circlePt (3 * π / 2) ≠ circlePt (π / 2) := fun e => by
      have := (hne e).2
      simp [hc.2] at this
      linarith
    have n32 : circlePt (3 * π / 2) ≠ circlePt π := fun e => by simpa [hc.1] using (hne e).1
    have h2π : circlePt (3 * π / 2 + π / 2) = circlePt 0 := by
      rw [show 3 * π / 2 + π / 2 = 0 + (1 : ℤ) * (2 * π) by push_cast; ring, hcp]
    obtain ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hgap a b hg <;>
      simp only [f, hq, h.periodic i b₀, hq₀, hq1, hq2, hq3, n10, n20, n21, n30, n31, n32,
        if_true, if_false]
    · refine ⟨by ring, ?_, ?_⟩
      · rw [show -b₀ + (b₀ + m * (2 * π)) = 0 + m * (2 * π) by ring, hcp]
      · rw [show -b₀ + (b₀ + m * (2 * π)) + π / 2 = π / 2 + m * (2 * π) by ring, hcp]
    · refine ⟨by ring, ?_, ?_⟩
      · rw [show π / 2 - b₁ + (b₁ + m * (2 * π)) = π / 2 + m * (2 * π) by ring, hcp]
      · rw [show π / 2 - b₁ + (b₁ + m * (2 * π)) + π / 2 = π + m * (2 * π) by ring, hcp]
    · refine ⟨by ring, ?_, ?_⟩
      · rw [show π - b₂ + (b₂ + m * (2 * π)) = π + m * (2 * π) by ring, hcp]
      · rw [show π - b₂ + (b₂ + m * (2 * π)) + π / 2 = 3 * π / 2 + m * (2 * π) by ring, hcp]
    · refine ⟨by ring, ?_, ?_⟩
      · rw [show 3 * π / 2 - b₃ + (b₃ + m * (2 * π)) = 3 * π / 2 + m * (2 * π) by ring, hcp]
      · rw [show 3 * π / 2 - b₃ + (b₃ + m * (2 * π)) + π / 2 =
          3 * π / 2 + π / 2 + m * (2 * π) by ring, hcp, h2π]

end Knot.Realises
