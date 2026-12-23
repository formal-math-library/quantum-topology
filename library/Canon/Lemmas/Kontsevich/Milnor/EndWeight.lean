/-
The weight of the ends of the edges of a string picture: inverse square roots of the distances
to the ends, and its integrals.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPicture
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The weight of the ends of a string picture

The forms of the pairs of edges of the picture of a Morse string link are unbounded at the ends
of the edges, where they grow like the inverse square root of the distance to the end.  The
*end weight* of a string picture at a height is the sum of these inverse square roots over all
the ends of all the edges.  It is integrable over every interval and its integral over an
interval of length `L` is at most a constant times `√L`.

## Main definitions and statements

* `Kontsevich.Milnor.intervalIntegrable_inv_sqrt_abs_sub`,
  `Kontsevich.Milnor.abs_integral_inv_sqrt_abs_sub_le`: the function `s ↦ 1 / √|s - a|` is
  integrable over every interval, with integral at most `4 √L` over an interval of length `L`.
* `StringPicture.endWeight`: the end weight.
* `StringPicture.abs_integral_endWeight_le`: its integral over an interval of length `L` is at
  most `8 c √L` for a picture with `c` edges.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

/-- The function `x ↦ x ^ (-1/2)` on the real line, which vanishes at the nonpositive numbers,
is `1 / √x`. -/
theorem rpow_neg_half_eq (x : ℝ) : x ^ (-(1 / 2) : ℝ) = (Real.sqrt x)⁻¹ := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx.le, inv_zero, Real.rpow_def_of_neg hx]
    have : Real.cos (-(1 / 2) * Real.pi) = 0 := by
      rw [neg_mul, Real.cos_neg, one_div, inv_mul_eq_div, Real.cos_pi_div_two]
    rw [this, mul_zero]
  · rw [Real.sqrt_zero, inv_zero, Real.zero_rpow (by norm_num)]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]

/-- The inverse square root of the distance to a point, as a sum of two one-sided functions. -/
theorem inv_sqrt_abs_sub_eq (a s : ℝ) :
    (Real.sqrt |s - a|)⁻¹ = (s - a) ^ (-(1 / 2) : ℝ) + (a - s) ^ (-(1 / 2) : ℝ) := by
  rw [rpow_neg_half_eq, rpow_neg_half_eq]
  rcases le_total a s with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h), inv_zero,
      add_zero]
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h),
      inv_zero, zero_add]

/-- The inverse square root of the distance to a point is integrable over every interval. -/
theorem intervalIntegrable_inv_sqrt_abs_sub (a x y : ℝ) :
    IntervalIntegrable (fun s => (Real.sqrt |s - a|)⁻¹) volume x y := by
  have h1 : IntervalIntegrable (fun s : ℝ => (s - a) ^ (-(1 / 2) : ℝ)) volume x y := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := x - a) (b := y - a)
      (r := -(1 / 2)) (by norm_num)).comp_sub_right a
    simpa using this
  have h2 : IntervalIntegrable (fun s : ℝ => (a - s) ^ (-(1 / 2) : ℝ)) volume x y := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := a - x) (b := a - y)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left a
    simpa using this
  exact (h1.add h2).congr fun s _ => (inv_sqrt_abs_sub_eq a s).symm

/-- The square roots of two real numbers differ by at most the square root of their distance
(the square root of a negative number being zero). -/
theorem abs_sqrt_sub_sqrt_le (u v : ℝ) : |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this v u (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt h)), abs_of_nonneg (sub_nonneg.2 h)]
  rcases le_total 0 v with hv | hv
  · rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt (sub_nonneg.2 h)
    have h2 := Real.sq_sqrt hv
    nlinarith [Real.sqrt_nonneg (u - v), Real.sqrt_nonneg v]
  · rw [Real.sqrt_eq_zero_of_nonpos hv, sub_zero]
    exact Real.sqrt_le_sqrt (by linarith)

/-- The integral of the inverse square root of the distance to a point over an interval of
length `L` is at most `4 √L`. -/
theorem abs_integral_inv_sqrt_abs_sub_le (a x y : ℝ) :
    |∫ s in x..y, (Real.sqrt |s - a|)⁻¹| ≤ 4 * Real.sqrt |y - x| := by
  have h1 : ∫ s in x..y, (s - a) ^ (-(1 / 2) : ℝ) =
      2 * (Real.sqrt (y - a) - Real.sqrt (x - a)) := by
    rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ => s ^ (-(1 / 2) : ℝ)),
      integral_rpow (Or.inl (by norm_num))]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    norm_num
    ring
  have h2 : ∫ s in x..y, (a - s) ^ (-(1 / 2) : ℝ) =
      2 * (Real.sqrt (a - x) - Real.sqrt (a - y)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1 / 2) : ℝ)),
      integral_rpow (Or.inl (by norm_num))]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    norm_num
    ring
  have hi1 : IntervalIntegrable (fun s : ℝ => (s - a) ^ (-(1 / 2) : ℝ)) volume x y := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := x - a) (b := y - a)
      (r := -(1 / 2)) (by norm_num)).comp_sub_right a
    simpa using this
  have hi2 : IntervalIntegrable (fun s : ℝ => (a - s) ^ (-(1 / 2) : ℝ)) volume x y := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := a - x) (b := a - y)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left a
    simpa using this
  have h3 : ∫ s in x..y, (Real.sqrt |s - a|)⁻¹ =
      2 * (Real.sqrt (y - a) - Real.sqrt (x - a)) +
        2 * (Real.sqrt (a - x) - Real.sqrt (a - y)) := by
    rw [← h1, ← h2, ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ => inv_sqrt_abs_sub_eq a s
  rw [h3]
  have e1 := abs_sqrt_sub_sqrt_le (y - a) (x - a)
  have e2 := abs_sqrt_sub_sqrt_le (a - x) (a - y)
  rw [show y - a - (x - a) = y - x by ring] at e1
  rw [show a - x - (a - y) = y - x by ring] at e2
  calc |2 * (Real.sqrt (y - a) - Real.sqrt (x - a)) + 2 * (Real.sqrt (a - x) - Real.sqrt (a - y))|
      ≤ |2 * (Real.sqrt (y - a) - Real.sqrt (x - a))| +
        |2 * (Real.sqrt (a - x) - Real.sqrt (a - y))| := abs_add_le _ _
    _ = 2 * |Real.sqrt (y - a) - Real.sqrt (x - a)| +
        2 * |Real.sqrt (a - x) - Real.sqrt (a - y)| := by
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ 4 * Real.sqrt |y - x| := by linarith

namespace StringPicture

variable {m : ℕ} (M : StringPicture m)

/-- The end weight of a string picture at the height `s`: the sum, over the two ends of the
intervals of heights of all the edges, of the inverse square root of the distance of `s` to the
end. -/
def endWeight (s : ℝ) : ℝ :=
  ∑ f : Fin M.c, ((Real.sqrt |s - M.lo f|)⁻¹ + (Real.sqrt |s - M.hi f|)⁻¹)

/-- The end weight is not negative. -/
theorem endWeight_nonneg (s : ℝ) : 0 ≤ M.endWeight s :=
  Finset.sum_nonneg fun _ _ =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- The inverse square root of the distance to the lower end of an edge is at most the end
weight. -/
theorem inv_sqrt_abs_sub_lo_le (e : Fin M.c) (s : ℝ) :
    (Real.sqrt |s - M.lo e|)⁻¹ ≤ M.endWeight s := by
  have h := Finset.single_le_sum (f := fun f : Fin M.c =>
    (Real.sqrt |s - M.lo f|)⁻¹ + (Real.sqrt |s - M.hi f|)⁻¹) (fun _ _ =>
      add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _)))
    (Finset.mem_univ e)
  exact (le_add_of_nonneg_right (inv_nonneg.2 (Real.sqrt_nonneg _))).trans h

/-- The inverse square root of the distance to the upper end of an edge is at most the end
weight. -/
theorem inv_sqrt_abs_sub_hi_le (e : Fin M.c) (s : ℝ) :
    (Real.sqrt |s - M.hi e|)⁻¹ ≤ M.endWeight s := by
  have h := Finset.single_le_sum (f := fun f : Fin M.c =>
    (Real.sqrt |s - M.lo f|)⁻¹ + (Real.sqrt |s - M.hi f|)⁻¹) (fun _ _ =>
      add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _)))
    (Finset.mem_univ e)
  exact (le_add_of_nonneg_left (inv_nonneg.2 (Real.sqrt_nonneg _))).trans h

/-- The inverse square root of the distance to the level of a critical point is at most the end
weight. -/
theorem inv_sqrt_abs_sub_tipLevel_le (e : Fin M.c) (s : ℝ) :
    (Real.sqrt |s - M.tipLevel e|)⁻¹ ≤ M.endWeight s := by
  unfold tipLevel Invariance.Picture.tipLevel
  split_ifs
  · exact M.inv_sqrt_abs_sub_hi_le e s
  · exact M.inv_sqrt_abs_sub_lo_le e s

/-- On a height of an edge, the weight of the edge is at most the end weight. -/
theorem edgeWeight_le_endWeight {e : Fin M.c} {s : ℝ} (hs : M.Alive e s) :
    M.edgeWeight e s ≤ M.endWeight s := by
  have h := Finset.single_le_sum (f := fun f : Fin M.c =>
    (Real.sqrt |s - M.lo f|)⁻¹ + (Real.sqrt |s - M.hi f|)⁻¹) (fun _ _ =>
      add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _)))
    (Finset.mem_univ e)
  refine le_trans (le_of_eq ?_) h
  change (Real.sqrt (s - M.lo e))⁻¹ + (Real.sqrt (M.hi e - s))⁻¹ = _
  rw [abs_of_pos (sub_pos.2 hs.1), abs_sub_comm, abs_of_pos (sub_pos.2 hs.2)]

/-- The end weight is integrable over every interval. -/
theorem intervalIntegrable_endWeight (x y : ℝ) : IntervalIntegrable M.endWeight volume x y := by
  have h := IntervalIntegrable.sum (μ := volume) (a := x) (b := y) Finset.univ
    (f := fun (f : Fin M.c) (s : ℝ) => (Real.sqrt |s - M.lo f|)⁻¹ + (Real.sqrt |s - M.hi f|)⁻¹)
    fun f _ => (intervalIntegrable_inv_sqrt_abs_sub _ x y).add
      (intervalIntegrable_inv_sqrt_abs_sub _ x y)
  have e : M.endWeight = ∑ f : Fin M.c, fun s : ℝ =>
      (Real.sqrt |s - M.lo f|)⁻¹ + (Real.sqrt |s - M.hi f|)⁻¹ := by
    funext s
    simp [endWeight, Finset.sum_apply]
  rw [e]
  exact h

/-- The integral of the end weight of a picture with `c` edges over an interval of length `L` is
at most `8 c √L`. -/
theorem abs_integral_endWeight_le (x y : ℝ) :
    |∫ s in x..y, M.endWeight s| ≤ 8 * M.c * Real.sqrt |y - x| := by
  unfold endWeight
  rw [intervalIntegral.integral_finsetSum fun f _ =>
    (intervalIntegrable_inv_sqrt_abs_sub _ x y).add (intervalIntegrable_inv_sqrt_abs_sub _ x y)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ f ∈ (Finset.univ : Finset (Fin M.c)),
      |∫ s in x..y, ((Real.sqrt |s - M.lo f|)⁻¹ + (Real.sqrt |s - M.hi f|)⁻¹)| ≤
        8 * Real.sqrt |y - x| := by
    intro f _
    rw [intervalIntegral.integral_add (intervalIntegrable_inv_sqrt_abs_sub _ x y)
      (intervalIntegrable_inv_sqrt_abs_sub _ x y)]
    have h1 := abs_integral_inv_sqrt_abs_sub_le (M.lo f) x y
    have h2 := abs_integral_inv_sqrt_abs_sub_le (M.hi f) x y
    have h3 := abs_add_le (∫ s in x..y, (Real.sqrt |s - M.lo f|)⁻¹)
      (∫ s in x..y, (Real.sqrt |s - M.hi f|)⁻¹)
    linarith
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end StringPicture

end Milnor

end Kontsevich

end
