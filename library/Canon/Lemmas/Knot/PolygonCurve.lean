/-
The closed polygon through a list of vertices, characterised by its values on the edges.
-/
import Canon.Knot.PolygonCode

/-!
# The closed polygon through a list of vertices

The closed curve of a vertex list is the only curve of period `2π` that runs through the edges of
the polygon one after another, each of them straight and at constant speed in an equal share of the
period.
-/

noncomputable section

open AffineMap Real

namespace Knot.PolygonCode

variable {c : RationalVertexList}

theorem periodic_curve (c : RationalVertexList) : Function.Periodic (curve c) (2 * π) := fun θ => by
  have h : Int.fract ((θ + 2 * π) / (2 * π)) = Int.fract (θ / (2 * π)) := by
    rw [add_div, div_self two_pi_pos.ne', Int.fract_add_one]
  simp only [curve, h]

theorem curve_edge_of_lt (hc : c ≠ []) {k : ℕ} (hk : k < c.length) {t : ℝ} (h₀ : 0 ≤ t)
    (h₁ : t < 1) :
    curve c (2 * π * ((k + t) / c.length)) = lineMap (vertex c k) (vertex c (k + 1)) t := by
  have hn : (0 : ℝ) < c.length := by exact_mod_cast List.length_pos_iff.2 hc
  have hk' : (k : ℝ) + 1 ≤ c.length := by exact_mod_cast hk
  have h : Int.fract (2 * π * ((k + t) / c.length) / (2 * π)) = (k + t) / c.length := by
    rw [mul_div_cancel_left₀ _ two_pi_pos.ne', Int.fract_eq_self]
    exact ⟨by positivity, (div_lt_one hn).2 (by linarith)⟩
  have hf : ⌊(k : ℝ) + t⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  have hr : Int.fract ((k : ℝ) + t) = t := by
    rw [add_comm, Int.fract_add_natCast, Int.fract_eq_self]
    exact ⟨h₀, h₁⟩
  simp only [curve, h, div_mul_cancel₀ _ hn.ne', hf, hr]

/-- **The closed polygon of a vertex list.**  For a nonempty list the curve is the only one of
period `2π` that passes from the `k`-th vertex to the next one straight and at constant speed, in
the `k`-th of as many equal parts of the period as there are vertices. -/
theorem eq_curve_iff (hc : c ≠ []) (γ : ℝ → ℝ × ℝ × ℝ) :
    γ = curve c ↔ Function.Periodic γ (2 * π) ∧ ∀ k < c.length, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ (2 * π * ((k + t) / c.length)) = lineMap (vertex c k) (vertex c (k + 1)) t := by
  have hn : (0 : ℝ) < c.length := by exact_mod_cast List.length_pos_iff.2 hc
  constructor
  · rintro rfl
    refine ⟨periodic_curve c, fun k hk t ht => ?_⟩
    rcases ht.2.lt_or_eq with h | rfl
    · exact curve_edge_of_lt hc hk ht.1 h
    rw [lineMap_apply_one]
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
    · have := curve_edge_of_lt hc h le_rfl one_pos
      rw [lineMap_apply_zero, add_zero] at this
      exact_mod_cast this
    · have h' : (k : ℝ) + 1 = c.length := by exact_mod_cast h
      have := curve_edge_of_lt hc (List.length_pos_iff.2 hc) le_rfl one_pos
      rw [lineMap_apply_zero, add_zero, Nat.cast_zero, zero_div, mul_zero] at this
      have hp := periodic_curve c 0
      rw [zero_add] at hp
      rw [h', div_self hn.ne', mul_one, hp, this]
      simp [vertex, ← h]
  · rintro ⟨hγ, h⟩
    funext θ
    let x := Int.fract (θ / (2 * π)) * c.length
    have hx₀ : 0 ≤ x := mul_nonneg (Int.fract_nonneg _) hn.le
    have hx : (⌊x⌋₊ : ℝ) + Int.fract x = x := by
      rw [natCast_floor_eq_intCast_floor hx₀, Int.floor_add_fract]
    have hθ : 2 * π * (((⌊x⌋₊ : ℝ) + Int.fract x) / c.length) =
        θ - ⌊θ / (2 * π)⌋ * (2 * π) := by
      rw [hx, mul_div_cancel_right₀ _ hn.ne', ← Int.self_sub_floor]
      field_simp
    have hk : ⌊x⌋₊ < c.length := (Nat.floor_lt hx₀).2 <| by
      simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (θ / (2 * π))) hn
    have := h _ hk (Int.fract x) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [hθ, hγ.sub_int_mul_eq] at this
    exact this

end Knot.PolygonCode
