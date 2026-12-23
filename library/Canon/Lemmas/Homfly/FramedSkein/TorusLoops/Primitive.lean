/-
The commutator of two primitive slopes whose sum has the largest possible length.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Decorate
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.SweepWord

/-!
# The commutator of the slopes `(d, -1)` and `(1, 1)`

The commutator of the lines of slopes `(d, -1)` and `(1, 1)` is the sum of the switches of their
`d + 1` crossings, the closed curves `A_(i,j)`, `i + j = d`, on the first axis.

## Main results

* `Homfly.TorusLoop.line_mul_sub`.
-/

noncomputable section

namespace Homfly.TorusLoop

open TorusAlgebra FramedAnnulus

variable {d : ℕ} [NeZero d] {R : Type*} [CommRing R] {a z δ : R}

/-- Equal intervals give equal elements. -/
theorem element_sweep_congr {l r l' r' : ℤ} (hl : l = l') (hr : r = r') (h₁ : l ≤ r)
    (h₂ : r ≤ l + (d + 1)) :
    element a z δ (isLoop_sweep h₁ h₂) =
      element a z δ (isLoop_sweep (d := d) (l := l') (r := r') (hl ▸ hr ▸ h₁) (hl ▸ hr ▸ h₂)) := by
  subst hl hr
  rfl

variable (d) in
/-- The element of the sweeping line above at the last `i` crossings of a turn. -/
def sweepElement (a z δ : R) (i : ℕ) : FramedSkeinAlgebra Surface.torusOrientation a z δ :=
  if h : i ≤ d + 1 then element a z δ (isLoop_sweep (d := d) (l := -(i : ℤ) - 1) (r := -1)
    (by omega) (by omega)) else 0

/-- Two neighbouring positions of the sweeping line differ by a closed curve on the first axis. -/
theorem sweepElement_sub {i : ℕ} (hi : i ≤ d) :
    sweepElement d a z δ i - sweepElement d a z δ (i + 1) =
      z • decorate a z δ 1 (closure a z δ (crossingWord (d + 1) (d - i))) := by
  rw [sweepElement, sweepElement, dif_pos (Nat.le_succ_of_le hi), dif_pos (Nat.succ_le_succ hi),
    element_sweep_succ (l := -((i + 1 : ℕ) : ℤ) - 1) (r := -1) (by omega) (by omega),
    element_sweep_congr (l := -((i + 1 : ℕ) : ℤ) - 1 + 1) (r := (-1 : ℤ) + 1)
      (l' := -(i : ℤ) - 1) (r' := 0) (by push_cast; ring) (by norm_num) (by omega) (by omega)]
  exact element_sweep_sub hi

/-- The sweeping line below everywhere. -/
theorem sweepElement_zero :
    sweepElement d a z δ 0 =
      element a z δ (isLoop_line d (-1) 0) * element a z δ (isLoop_line 1 1 0) := by
  rw [element_line_height 1 0 (-1), ← element_sweep_empty (-1), sweepElement,
    dif_pos (Nat.zero_le _)]

/-- The sweeping line above everywhere. -/
theorem sweepElement_full :
    sweepElement d a z δ (d + 1) =
      element a z δ (isLoop_line 1 1 0) * element a z δ (isLoop_line d (-1) 0) := by
  rw [element_line_height 1 0 1, ← element_sweep_full (-((d : ℤ) + 1) - 1), sweepElement,
    dif_pos le_rfl]
  exact element_sweep_congr (by push_cast; ring) (by ring) (by omega) (by omega)

variable (d) in
/-- **The sum of the switches**: the commutator of the two lines. -/
theorem line_mul_sub :
    (element a z δ (isLoop_line d (-1) 0) * element a z δ (isLoop_line 1 1 0) -
        element a z δ (isLoop_line 1 1 0) * element a z δ (isLoop_line d (-1) 0) :
      FramedSkeinAlgebra Surface.torusOrientation a z δ) =
      z • decorate a z δ 1 (∑ j ∈ Finset.range (d + 1),
          closure a z δ (crossingWord (d + 1) j)) := by
  rw [← sweepElement_zero (d := d), ← sweepElement_full (d := d), ← Finset.sum_range_sub',
    ← Finset.sum_range_reflect (fun j => closure a z δ (crossingWord (d + 1) j)), map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sweepElement_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), Nat.add_sub_cancel]

end Homfly.TorusLoop
