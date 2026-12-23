/-
Discs in a row and their squares.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Discs

/-!
# Discs in a row and their squares

The square of a disc in a row meets no other disc, and the points of the square off the closed disc
lie outside.  The discs are convex, and they repeat after a turn.

## Main statements

* `FurtherProofs.SplitCircles.IsRow.mem_disc`: the disc of a square.
* `FurtherProofs.SplitCircles.IsRow.notMem_closure_of_lt`: the rest of the square lies outside.
-/

open Set

namespace FurtherProofs.SplitCircles

theorem convex_disc (c r : ℝ) : Convex ℝ (disc c r) := by
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [disc, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add,
    Prod.smul_snd] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hy
  nlinarith [mul_nonneg (mul_nonneg ha.le hb) (sq_nonneg (x.1 - y.1)),
    mul_nonneg (mul_nonneg ha.le hb) (sq_nonneg (x.2 - y.2)), mul_lt_mul_of_pos_left hx ha,
    mul_le_mul_of_nonneg_left hy.le hb]

namespace IsRow

variable {K : Set ℝ} {r R : ℝ} (h : IsRow K r R)

include h

/-- The centres near one point are equal. -/
theorem eq_of_abs_lt {c c' y : ℝ} (hc : c ∈ K) (hc' : c' ∈ K) (h1 : |y - c| ≤ R)
    (h2 : |y - c'| < R) : c = c' := by
  by_contra hne
  have := abs_sub_le c y c'
  rw [abs_sub_comm c y] at this
  linarith [h.le hc hc' hne]

/-- A point of the discs in the square of `c` lies in the disc of `c`. -/
theorem mem_disc {c : ℝ} {x : ℝ × ℝ} (hc : c ∈ K) (hx : x ∈ discs K r) (h1 : |x.1 - c| ≤ R) :
    x ∈ disc c r := by
  obtain ⟨c', hc', hx⟩ := mem_iUnion₂.1 hx
  rwa [h.eq_of_abs_lt hc hc' h1]
  refine lt_trans (abs_lt_of_sq_lt_sq ?_ h.pos.le) h.lt
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hx

/-- The points of the square of a disc off the closed disc lie outside. -/
theorem notMem_closure_of_lt {c : ℝ} {x : ℝ × ℝ} (hc : c ∈ K) (h1 : |x.1 - c| ≤ R)
    (h2 : r ^ 2 < (x.1 - c) ^ 2 + x.2 ^ 2) : x ∉ closure (discs K r) := by
  refine h.notMem_closure.2 fun b hb => lt_of_not_ge fun hxb => h2.not_ge ?_
  rwa [h.eq_of_abs_lt hc hb h1]
  exact (abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hxb)
    h.pos.le).trans_lt h.lt

/-- The discs repeat after a turn. -/
theorem add_mem_discs_iff {y z : ℝ} : (y + 2 * Real.pi, z) ∈ discs K r ↔ (y, z) ∈ discs K r := by
  simp only [discs, mem_iUnion₂, disc, mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, hx⟩
    refine ⟨c - 2 * Real.pi, h.add_mem_iff.1 (by simpa), ?_⟩
    convert hx using 3
    ring
  · rintro ⟨c, hc, hx⟩
    exact ⟨c + 2 * Real.pi, h.add_mem_iff.2 hc, by simpa⟩

end IsRow

end FurtherProofs.SplitCircles
