/-
Arcs of the round unknot cut out by a bound on the height or on the first coordinate, and a test
for membership in a closed ball of `ℝ³` about the origin.
-/
import Canon.Lemmas.Knot.RaiseMaximum

/-!
# Arcs of the round unknot

The round unknot is the circle `s ↦ (cos s, 0, sin s)`.  The part of it at height at least `1 / 2`
is the arc of the parameters `[π / 6, 5π / 6]`, and the part with first coordinate at least
`1 / 2` is the arc of the parameters `[-π / 3, π / 3]`.

* `Knot.half_le_sin_iff`: `1 / 2 ≤ sin s` exactly when `s` is a point of `[π / 6, 5π / 6]` up to
  a multiple of `2π`.
* `Knot.inter_range_roundUnknot_of_sin`, `Knot.inter_range_roundUnknot_of_cos`: a set whose
  trace on the round unknot is cut out by `1 / 2 ≤ sin s`, or by `1 / 2 ≤ cos s`, meets the knot
  in one arc.
* `Knot.mem_closedBall_zero_of_sq_le`: a point of `ℝ³` whose coordinates have squares of sum at
  most `r ^ 2` lies in the closed ball of radius `r` about the origin.
-/

open scoped Manifold ContDiff Topology

namespace Knot

open Kontsevich (roundUnknot)

/-- On `[π / 6, 5π / 6]` the sine is at least `1 / 2`. -/
theorem half_le_sin_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6)) : 1 / 2 ≤ Real.sin t := by
  obtain ⟨h1, h2⟩ := ht
  have hpi := Real.pi_pos
  rcases le_total t (Real.pi / 2) with h | h
  · rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← Real.sin_pi_div_six, ← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- A parameter of `[0, 2π)` at which the sine is at least `1 / 2` lies in `[π / 6, 5π / 6]`. -/
theorem mem_Icc_of_half_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 2 * Real.pi)
    (h : 1 / 2 ≤ Real.sin t) : t ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6) := by
  have hpi := Real.pi_pos
  constructor
  · by_contra hc
    have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := t) (y := Real.pi / 6)
      (by linarith) (by linarith) (not_le.1 hc)
    rw [Real.sin_pi_div_six] at hlt
    linarith
  · by_contra hc
    have hc' := not_le.1 hc
    rcases le_or_gt t Real.pi with hle | hgt
    · have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := Real.pi - t) (y := Real.pi / 6)
        (by linarith) (by linarith) (by linarith)
      rw [Real.sin_pi_sub, Real.sin_pi_div_six] at hlt
      linarith
    · have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := t - 2 * Real.pi) (by linarith)
        (by linarith)
      rw [Real.sin_sub_two_pi] at hneg
      linarith

/-- The sine is at least `1 / 2` at `s` exactly when `s` differs by a multiple of `2π` from a
point of `[π / 6, 5π / 6]`. -/
theorem half_le_sin_iff (s : ℝ) :
    1 / 2 ≤ Real.sin s ↔
      ∃ t ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6), ∃ k : ℤ, t = s - k * (2 * Real.pi) := by
  constructor
  · intro h
    refine ⟨s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi), ?_, ⌊s / (2 * Real.pi)⌋, rfl⟩
    refine mem_Icc_of_half_le_sin (Int.sub_floor_div_mul_nonneg s Real.two_pi_pos)
      (Int.sub_floor_div_mul_lt s Real.two_pi_pos) ?_
    rw [Real.sin_sub_int_mul_two_pi]
    exact h
  · rintro ⟨t, ht, k, rfl⟩
    have h := half_le_sin_of_mem_Icc ht
    rwa [Real.sin_sub_int_mul_two_pi] at h

/-- A set that contains the point of parameter `s` of the round unknot exactly when
`1 / 2 ≤ sin s` meets the round unknot in the arc of the parameters `[π / 6, 5π / 6]`. -/
theorem inter_range_roundUnknot_of_sin {N : Set (EuclideanSpace ℝ (Fin 3))}
    (hN : ∀ s, roundUnknot 0 s ∈ N ↔ 1 / 2 ≤ Real.sin s) :
    N ∩ Set.range (roundUnknot 0) =
      roundUnknot 0 '' Set.Icc (Real.pi / 6) (5 * Real.pi / 6) := by
  ext x
  constructor
  · rintro ⟨hx, s, rfl⟩
    obtain ⟨t, ht, k, rfl⟩ := (half_le_sin_iff s).1 ((hN s).1 hx)
    exact ⟨_, ht, (roundUnknot.periodic 0).sub_int_mul_eq k⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(hN t).2 (half_le_sin_of_mem_Icc ht), t, rfl⟩

/-- A set that contains the point of parameter `s` of the round unknot exactly when
`1 / 2 ≤ cos s` meets the round unknot in the arc of the parameters `[-π / 3, π / 3]`. -/
theorem inter_range_roundUnknot_of_cos {N : Set (EuclideanSpace ℝ (Fin 3))}
    (hN : ∀ s, roundUnknot 0 s ∈ N ↔ 1 / 2 ≤ Real.cos s) :
    N ∩ Set.range (roundUnknot 0) =
      roundUnknot 0 '' Set.Icc (-(Real.pi / 3)) (Real.pi / 3) := by
  ext x
  constructor
  · rintro ⟨hx, s, rfl⟩
    have h : 1 / 2 ≤ Real.sin (s + Real.pi / 2) := by
      rw [Real.sin_add_pi_div_two]
      exact (hN s).1 hx
    obtain ⟨t, ⟨ht1, ht2⟩, k, hk⟩ := (half_le_sin_iff _).1 h
    refine ⟨t - Real.pi / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [show t - Real.pi / 2 = s - k * (2 * Real.pi) by rw [hk]; ring]
    exact (roundUnknot.periodic 0).sub_int_mul_eq k
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨(hN t).2 ?_, t, rfl⟩
    rw [← Real.sin_add_pi_div_two]
    exact half_le_sin_of_mem_Icc ⟨by linarith, by linarith⟩

/-- A point of `ℝ³` whose coordinates have squares of sum at most `r ^ 2` lies in the closed
ball of radius `r` about the origin. -/
theorem mem_closedBall_zero_of_sq_le {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ r ^ 2) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r := by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_iff.2 ⟨hr, h⟩

end Knot
