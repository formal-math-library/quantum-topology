/-
A map of three-space that moves the points of a sphere towards the four points of a mutation.
-/
import Canon.Knot.ConwayMutation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Squeezing a sphere to four points

The planes `x₀ = 0` and `x₁ = 0` cut every sphere about the origin into four parts, each of which
contains one of the four radii through the points `(±1/√2, ±1/√2, 0)`.  The squares of the
coordinates, moved linearly, carry a point of a part to the radius in it along the sphere.

* `Knot.TransverseMutation.squeeze b x`: the point `x` moved along its sphere; it stays for `b = 1`
  and comes to the radius for `b = 0`.
-/

open scoped ContDiff
open Real Set

noncomputable section

namespace Knot.TransverseMutation

/-- The point `x` moved along the sphere about the origin on which it lies: the squares of its
first two coordinates move linearly towards half the squared norm, the third coordinate shrinks to
zero. -/
def squeeze (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 * √(b ^ 2 + (1 - b ^ 2) * ‖x‖ ^ 2 / (2 * x 0 ^ 2)),
    x 1 * √(b ^ 2 + (1 - b ^ 2) * ‖x‖ ^ 2 / (2 * x 1 ^ 2)), b * x 2]

/-- For `b = 1` nothing moves. -/
theorem squeeze_one (x : EuclideanSpace ℝ (Fin 3)) : squeeze 1 x = x := by
  ext i
  fin_cases i <;> simp [squeeze]

/-- A half turn keeps the norm. -/
theorem norm_halfTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ‖halfTurn a x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [halfTurn]
  split_ifs <;> simp

/-- The motion commutes with the half turns. -/
theorem squeeze_halfTurn (b : ℝ) (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    squeeze b (halfTurn a x) = halfTurn a (squeeze b x) := by
  have h : ∀ i, halfTurn a x i = if i = a then x i else -x i := fun i => rfl
  ext i
  simp only [squeeze, norm_halfTurn, h]
  fin_cases i <;> fin_cases a <;> simp [halfTurn]

variable {b : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- The squared norm in coordinates. -/
theorem norm_sq_eq_coordinates (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The number under the root is positive. -/
theorem squeeze_pos (hb : b ^ 2 ≤ 1) {i : Fin 3} (hx : x i ≠ 0) :
    0 < b ^ 2 + (1 - b ^ 2) * ‖x‖ ^ 2 / (2 * x i ^ 2) := by
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  have h1 : 0 < ‖x‖ ^ 2 / (2 * x i ^ 2) := by positivity
  rw [mul_div_assoc]
  rcases hb.lt_or_eq with h | h
  · have := mul_pos (sub_pos.2 h) h1
    positivity
  · simp [h]

/-- The motion keeps the norm. -/
theorem norm_squeeze (hb : b ^ 2 ≤ 1) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) : ‖squeeze b x‖ = ‖x‖ := by
  have h : ‖squeeze b x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_coordinates (squeeze b x)]
    simp only [squeeze, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (squeeze_pos hb h0).le, sq_sqrt (squeeze_pos hb h1).le]
    have h2 := norm_sq_eq_coordinates x
    field_simp
    nlinarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The signs of the first two coordinates are kept. -/
theorem squeeze_mul_pos (hb : b ^ 2 ≤ 1) {i : Fin 3} (hi : i ≠ 2) (hx : x i ≠ 0) :
    0 < squeeze b x i * x i := by
  have h := sqrt_pos.2 (squeeze_pos hb hx)
  have h2 : 0 < x i * x i := mul_self_pos.2 hx
  fin_cases i
  · simpa [squeeze, mul_right_comm] using mul_pos h2 h
  · simpa [squeeze, mul_right_comm] using mul_pos h2 h
  · exact absurd rfl hi

/-- For `b = 0` the point comes to the radius in its part of the sphere. -/
theorem squeeze_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints)
    (h0 : 0 < x 0 * p 0) (h1 : 0 < x 1 * p 1) : squeeze 0 x = ‖x‖ • p := by
  have key : ∀ s t : ℝ, |t| = (√2)⁻¹ → 0 < s * t →
      s * √(‖x‖ ^ 2 / (2 * s ^ 2)) = ‖x‖ * t := fun s t ht hst => by
    have hs : s ≠ 0 := fun h => by simp [h] at hst
    have e1 : √(‖x‖ ^ 2 / (2 * s ^ 2)) = ‖x‖ / (√2 * |s|) := by
      rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _), sqrt_mul zero_le_two, sqrt_sq_eq_abs]
    have e2 : t = s / |s| * (√2)⁻¹ := by
      rw [← ht]
      rcases lt_or_gt_of_ne hs with h | h
      · have : t < 0 := by nlinarith
        rw [abs_of_neg h, abs_of_neg this]
        field_simp
      · have : 0 < t := by nlinarith
        rw [abs_of_pos h, abs_of_pos this]
        field_simp
    rw [e1, e2]
    field_simp
  ext i
  fin_cases i
  · simpa [squeeze] using key (x 0) (p 0) hp.1 h0
  · simpa [squeeze] using key (x 1) (p 1) hp.2.1 h1
  · simp [squeeze, hp.2.2]

/-- The four points lie on the unit sphere. -/
theorem norm_of_mem_mutationPoints {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    ‖p‖ = 1 := by
  have h : ‖p‖ ^ 2 = 1 := by
    rw [norm_sq_eq_coordinates, ← sq_abs (p 0), ← sq_abs (p 1), hp.1, hp.2.1, hp.2.2, inv_pow,
      sq_sqrt zero_le_two]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).1 h

/-- The four points lie off the two planes. -/
theorem ne_zero_of_mem_mutationPoints {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 := by
  have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
  exact ⟨abs_pos.1 (hp.1 ▸ hs), abs_pos.1 (hp.2.1 ▸ hs)⟩

/-- Different points lie in different parts. -/
theorem eq_of_mem_mutationPoints {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints)
    (hq : q ∈ mutationPoints) (h0 : 0 < p 0 * q 0) (h1 : 0 < p 1 * q 1) : p = q := by
  have key : ∀ s t : ℝ, |s| = (√2)⁻¹ → |t| = (√2)⁻¹ → 0 < s * t → s = t := fun s t hs ht h => by
    rcases abs_eq_abs.1 (hs.trans ht.symm) with h' | h'
    · exact h'
    · rw [h'] at h
      nlinarith [mul_self_nonneg t]
  ext i
  fin_cases i
  · exact key _ _ hp.1 hq.1 h0
  · exact key _ _ hp.2.1 hq.2.1 h1
  · exact hp.2.2.trans hq.2.2.symm

/-- The four points are finitely many. -/
theorem finite_mutationPoints : mutationPoints.Finite := by
  refine (finite_range fun b : Bool × Bool =>
    (!₂[if b.1 then (√2)⁻¹ else -(√2)⁻¹, if b.2 then (√2)⁻¹ else -(√2)⁻¹, 0] :
      EuclideanSpace ℝ (Fin 3))).subset fun p hp => ?_
  have key : ∀ s : ℝ, |s| = (√2)⁻¹ → ∃ b : Bool, (if b then (√2)⁻¹ else -(√2)⁻¹) = s :=
    fun s hs => by
      rcases eq_or_eq_neg_of_abs_eq hs with h | h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, by simp [h]⟩
  obtain ⟨b, hb⟩ := key _ hp.1
  obtain ⟨c, hc⟩ := key _ hp.2.1
  refine ⟨(b, c), ?_⟩
  ext i
  fin_cases i
  · exact hb
  · exact hc
  · exact hp.2.2.symm

/-- Each of the four parts contains one of the four points. -/
theorem exists_mem_mutationPoints (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    ∃ p ∈ mutationPoints, 0 < x 0 * p 0 ∧ 0 < x 1 * p 1 := by
  have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
  have key : ∀ s : ℝ, s ≠ 0 → ∃ t : ℝ, |t| = (√2)⁻¹ ∧ 0 < s * t := fun s h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨-(√2)⁻¹, by rw [abs_neg, abs_of_pos hs], mul_pos_of_neg_of_neg h (neg_neg_of_pos hs)⟩
    · exact ⟨(√2)⁻¹, abs_of_pos hs, mul_pos h hs⟩
  obtain ⟨s, hs, hs'⟩ := key _ h0
  obtain ⟨t, ht, ht'⟩ := key _ h1
  exact ⟨!₂[s, t, 0], ⟨by simpa using hs, by simpa using ht, by simp⟩, by simpa using hs',
    by simpa using ht'⟩

/-- The motion is smooth away from the two planes. -/
theorem contDiffAt_squeeze (hb : b ^ 2 ≤ 1) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => squeeze z.1 z.2) (b, x) := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 i) (b, x) := fun i => by fun_prop
  have hr : ∀ i : Fin 3, x i ≠ 0 → ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      z.2 i * √(z.1 ^ 2 + (1 - z.1 ^ 2) * ‖z.2‖ ^ 2 / (2 * z.2 i ^ 2))) (b, x) := fun i hi => by
    refine (hc i).mul (ContDiffAt.sqrt ?_ (squeeze_pos hb hi).ne')
    refine (contDiffAt_fst.pow 2).add (ContDiffAt.div ?_ ?_ (by simpa using hi))
    · exact (contDiffAt_const.sub (contDiffAt_fst.pow 2)).mul (contDiffAt_snd.norm_sq ℝ)
    · exact contDiffAt_const.mul ((hc i).pow 2)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simpa [squeeze] using hr 0 h0
  · simpa [squeeze] using hr 1 h1
  · simpa [squeeze] using contDiffAt_fst.mul (hc 2)

end Knot.TransverseMutation
