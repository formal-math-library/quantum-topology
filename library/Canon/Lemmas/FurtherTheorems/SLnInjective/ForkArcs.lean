/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallTurn

/-!
# The arcs of a fork at a wall

Two legs of a vertex near a wall leave it away from the wall, turn one after the other and come back
to the wall beside the vertex.

## Main definitions

* `FurtherTheorems.SLnInjective.forkDist`, `FurtherTheorems.SLnInjective.forkPlace`: the distances of the
  arcs from the wall and their places along it.
* `FurtherTheorems.SLnInjective.endHeight`: the heights of the arcs near their ends at the wall.

## Main results

* `FurtherTheorems.SLnInjective.isTurning_fork`: each of the arcs turns back once.
-/

open scoped ContDiff
open Set Real Skein.WebPicture TangleB.Curve

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The time of the arch in a tangle at the time `t` of an arc that starts at the vertex. -/
def forkTime (i : Fin 2) (t : ℝ) : ℝ :=
  (34 + 16 * (i : ℕ) - t) / 16

/-- The distance from the wall of the arc `i`: it leaves the vertex away from the wall, turns and
comes back to the wall. -/
def forkDist (i : Fin 2) (t : ℝ) : ℝ :=
  18 + 16 * (i : ℕ) + 16 * smoothHump (forkTime i t)

/-- The place along the wall of the arc `i` from the leg at the place `b` to the end at `a`. -/
def forkPlace (a b : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  a - (a - b) * smoothStep (forkTime i t)

/-- The time at which the arc `i` arrives at the wall. -/
def forkEnd (i : Fin 2) : ℝ :=
  52 + 32 * (i : ℕ)

/-- The height of the arc `i` at the distance `x` from the wall, near its end. -/
def endHeight (i : Fin 2) (x : ℝ) : ℝ :=
  12 * (1 - smoothTransition (4 * x - 2)) *
    (3 / 4 + strandPos 2 i * smoothTransition (5 / 2 - 10 * x))

variable {i : Fin 2} {a b t x : ℝ}

theorem hasDerivAt_forkTime (i : Fin 2) (t : ℝ) : HasDerivAt (forkTime i) (-1 / 16) t :=
  ((hasDerivAt_id t).const_sub _).div_const 16

theorem contDiff_forkTime (i : Fin 2) : ContDiff ℝ ∞ (forkTime i) :=
  (contDiff_const.sub contDiff_id).div_const 16

theorem hasDerivAt_forkDist (i : Fin 2) (t : ℝ) :
    HasDerivAt (forkDist i) (-deriv smoothHump (forkTime i t)) t := by
  refine (((((smoothHump_contDiff.differentiable (by simp)) _).hasDerivAt.comp t
    (hasDerivAt_forkTime i t)).const_mul 16).const_add (18 + 16 * ((i : ℕ) : ℝ))).congr_deriv ?_
  ring

theorem hasDerivAt_forkPlace (a b : ℝ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (forkPlace a b i) ((a - b) / 16 * deriv smoothStep (forkTime i t)) t := by
  refine ((((smoothStep_differentiableAt _).hasDerivAt.comp t
    (hasDerivAt_forkTime i t)).const_mul (a - b)).const_sub a).congr_deriv ?_
  ring

theorem contDiff_endHeight (i : Fin 2) : ContDiff ℝ ∞ (endHeight i) :=
  (contDiff_const.mul (contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))).mul (contDiff_const.add
      (contDiff_const.mul (smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))))

/-- The hump lies above everything below `t` and `1 - t`. -/
theorem lt_smoothHump {m : ℝ} (h : m < t) (h' : m < 1 - t) : m < smoothHump t := by
  rw [smoothHump_eq]
  have h0 := smoothStep_nonneg t
  have h1 := smoothStep_le_one t
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]
    linarith
  · nlinarith [mul_pos h2 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 h).le]

/-- The hump is at most `1 / 2`. -/
theorem smoothHump_le_half (t : ℝ) : smoothHump t ≤ 1 / 2 := by
  rcases eq_or_ne t (1 / 2) with rfl | h
  exacts [smoothHump_half.le, (smoothHump_lt_half h).le]

/-- The arcs are the legs of the vertex near it. -/
theorem forkDist_forkPlace_of_le (i : Fin 2) (a b : ℝ) (ht : t ≤ 4) :
    forkDist i t = t ∧ forkPlace a b i t = b := by
  have h : 2 / 3 ≤ forkTime i t := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [forkTime]
    linarith
  rw [forkDist, forkPlace, smoothHump_of_ge h, smoothStep_of_ge h, forkTime]
  constructor <;> ring

/-- The arcs arrive at the wall. -/
theorem forkDist_forkPlace_of_ge (i : Fin 2) (a b : ℝ) (ht : forkEnd i - 3 ≤ t) :
    forkDist i t = forkEnd i - t ∧ forkPlace a b i t = a := by
  rw [forkEnd] at ht ⊢
  have h : forkTime i t ≤ 1 / 3 := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [forkTime]
    linarith
  rw [forkDist, forkPlace, smoothHump_of_le h, smoothStep_of_le h, forkTime]
  constructor <;> ring

/-- The ends of the arcs. -/
theorem forkDist_forkPlace_forkEnd (i : Fin 2) (a b : ℝ) :
    forkDist i (forkEnd i) = 0 ∧ forkPlace a b i (forkEnd i) = a := by
  simpa using forkDist_forkPlace_of_ge i a b (t := forkEnd i) (by linarith)

/-- The distance from the wall is at least that from the nearer end of the arc. -/
theorem lt_forkDist {m : ℝ} (h : m < t) (h' : m < forkEnd i - t) : m < forkDist i t := by
  rw [forkEnd] at h'
  have h := lt_smoothHump (t := forkTime i t) (m := (m - (18 + 16 * (i : ℕ))) / 16)
    (by rw [forkTime]; linarith) (by rw [forkTime]; linarith)
  rw [forkDist]
  linarith

/-- Between their ends the arcs are inside the surface. -/
theorem forkDist_pos (ht : t ∈ Ioo 0 (forkEnd i)) : 0 < forkDist i t :=
  lt_forkDist ht.1 (sub_pos.2 ht.2)

/-- The arcs turn at a bounded distance. -/
theorem forkDist_le (i : Fin 2) (t : ℝ) : forkDist i t ≤ 26 + 16 * (i : ℕ) := by
  have := smoothHump_le_half (forkTime i t)
  rw [forkDist]
  linarith

/-- The arcs turn back once. -/
theorem isTurning_fork (i : Fin 2) (h : b < a) (t : ℝ) :
    IsTurning 1 (t - forkEnd i / 2) (deriv (forkDist i) t) (deriv (forkPlace a b i) t) := by
  have h2 := isTurning_smoothHump one_pos (forkTime i t)
  have h3 : 0 < (a - b) / 16 := by linarith
  rw [(hasDerivAt_forkDist i t).deriv, (hasDerivAt_forkPlace a b i t).deriv]
  refine ⟨?_, fun h0 => ?_⟩
  · rw [one_mul]
    exact mul_nonneg h3.le (deriv_smoothStep_nonneg _)
  · have h4 := h2.2 ((mul_eq_zero.1 h0).resolve_left h3.ne')
    have h5 : t - forkEnd i / 2 = -16 * (forkTime i t - 1 / 2) := by
      rw [forkTime, forkEnd]
      ring
    rw [h5]
    linarith

/-- The height away from the wall. -/
theorem endHeight_of_le (i : Fin 2) (hx : 3 / 4 ≤ x) : endHeight i x = 0 := by
  rw [endHeight, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The height at the wall. -/
theorem endHeight_zero (i : Fin 2) : endHeight i 0 = 3 + 12 * (i : ℕ) := by
  rw [endHeight, smoothTransition.zero_of_nonpos (by norm_num),
    smoothTransition.one_of_one_le (by norm_num)]
  fin_cases i <;> norm_num [strandPos]

/-- The heights are between those of the vertex and `9` or `15`. -/
theorem endHeight_mem_Icc (i : Fin 2) (x : ℝ) : endHeight i x ∈ Icc 0 (9 + 6 * ((i : ℕ) : ℝ)) := by
  have h0 := smoothTransition.nonneg (4 * x - 2)
  have h1 := smoothTransition.le_one (4 * x - 2)
  have h2 := smoothTransition.nonneg (5 / 2 - 10 * x)
  have h3 := smoothTransition.le_one (5 / 2 - 10 * x)
  have h4 : 3 / 4 + strandPos 2 i * smoothTransition (5 / 2 - 10 * x) ∈
      Icc (0 : ℝ) (3 / 4 + 1 / 2 * (i : ℕ)) := by
    fin_cases i
    · have h : strandPos 2 (⟨0, by decide⟩ : Fin 2) = -1 / 2 := by norm_num [strandPos]
      constructor <;> simp only [h] <;> push_cast <;> linarith
    · have h : strandPos 2 (⟨1, by decide⟩ : Fin 2) = 1 / 2 := by norm_num [strandPos]
      constructor <;> simp only [h] <;> push_cast <;> linarith
  rw [endHeight]
  refine ⟨mul_nonneg (by linarith) h4.1, ?_⟩
  nlinarith [h4.1, h4.2, mul_nonneg h0 h4.1]

end FurtherTheorems.SLnInjective
