/-
Strips of tori on an end of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PositiveTime

/-!
# Strips of tori

A part of an end of a framed four-manifold has coordinates in a half space, the first of which is
the time, and two elements of the group of a covering act by the unit translations in the last two
directions.  So below the covering there is a torus for each time and each value of the second
coordinate.  The loops in these tori are families of paths.

## Main definitions

* `FurtherProofs.PropertyP.TorusStrip e G`: strips of tori.
* `FurtherProofs.PropertyP.TorusStrip.loops`: the families of loops.
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Coordinates on a part of an end, in which two elements of the group of the covering are the unit
translations in the last two directions. -/
structure TorusStrip (e : Fin 4 → (x : M) → TangentSpace I x) (G : Type*) [Group G]
    [MulAction G M] where
  /-- The coordinates. -/
  coord : (Fin 4 → ℝ) → M
  /-- The coordinate fields in the frame, which do not depend on the time. -/
  matrix : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  /-- The translation in the third direction. -/
  first : G
  /-- The translation in the fourth direction. -/
  second : G
  contMDiffOn_coord : ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) I ∞ coord {p | 0 < p 0}
  contDiff_matrix (i j : Fin 4) : ContDiff ℝ ∞ fun x => matrix x i j
  det_matrix_ne_zero (x : Fin 3 → ℝ) : (matrix x).det ≠ 0
  mfderiv_coord {p : Fin 4 → ℝ} (hp : 0 < p 0) (i : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) I coord p (Pi.single i 1) =
      ∑ j, matrix (fun k => p k.succ) i j • e j (coord p)
  coord_add_first {p : Fin 4 → ℝ} (hp : 0 < p 0) : coord (p + Pi.single 2 1) = first • coord p
  coord_add_second {p : Fin 4 → ℝ} (hp : 0 < p 0) : coord (p + Pi.single 3 1) = second • coord p
  exists_eq_pow (g : G) : ∃ m n : ℕ, g = first ^ m * second ^ n
  exists_eq_add {p p' : Fin 4 → ℝ} : 0 < p 0 → 0 < p' 0 → coord p' = coord p →
    ∃ m n : ℤ, p' = p + Pi.single 2 (m : ℝ) + Pi.single 3 (n : ℝ)

variable {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace TorusStrip

/-- The directions of three loops in a torus. -/
def direction : Fin 3 → Fin 4 → ℝ :=
  ![Pi.single 2 1, Pi.single 3 1, Pi.single 2 1 + Pi.single 3 1]

theorem direction_apply_zero (m : Fin 3) : direction m 0 = 0 := by
  fin_cases m <;> simp [direction]

theorem direction_apply_one (m : Fin 3) : direction m 1 = 0 := by
  fin_cases m <;> simp [direction]

theorem direction_ne_zero (m : Fin 3) : direction m ≠ 0 := fun h => by
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  fin_cases m <;> simp [direction] at h2 h3

variable (Φ : TorusStrip e G) {p : Fin 4 → ℝ}

/-- The elements of the group which belong to the three loops. -/
def element : Fin 3 → G :=
  ![Φ.first, Φ.second, Φ.first * Φ.second]

theorem coord_add_direction (hp : 0 < p 0) (m : Fin 3) :
    Φ.coord (p + direction m) = Φ.element m • Φ.coord p := by
  fin_cases m
  · exact Φ.coord_add_first hp
  · exact Φ.coord_add_second hp
  · have h : 0 < (p + Pi.single 3 1 : Fin 4 → ℝ) 0 := by simpa
    show Φ.coord (p + (Pi.single 2 1 + Pi.single 3 1)) = (Φ.first * Φ.second) • Φ.coord p
    rw [add_comm (Pi.single 2 1 : Fin 4 → ℝ), ← add_assoc, Φ.coord_add_first h,
      Φ.coord_add_second hp, mul_smul]

/-- The group acts by translations. -/
theorem exists_smul_eq (g : G) : ∃ m n : ℕ, ∀ p : Fin 4 → ℝ, 0 < p 0 →
    g • Φ.coord p = Φ.coord (p + Pi.single 2 (m : ℝ) + Pi.single 3 (n : ℝ)) := by
  obtain ⟨m, n, rfl⟩ := Φ.exists_eq_pow g
  have h1 : ∀ (n : ℕ) (p : Fin 4 → ℝ), 0 < p 0 →
      Φ.second ^ n • Φ.coord p = Φ.coord (p + Pi.single 3 (n : ℝ)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro p hp
      have h : 0 < (p + Pi.single 3 (n : ℝ) : Fin 4 → ℝ) 0 := by simpa
      rw [pow_succ', mul_smul, ih p hp, ← Φ.coord_add_second h, add_assoc, ← Pi.single_add,
        Nat.cast_succ]
  have h2 : ∀ (m : ℕ) (p : Fin 4 → ℝ), 0 < p 0 →
      Φ.first ^ m • Φ.coord p = Φ.coord (p + Pi.single 2 (m : ℝ)) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro p hp
      have h : 0 < (p + Pi.single 2 (m : ℝ) : Fin 4 → ℝ) 0 := by simpa
      rw [pow_succ', mul_smul, ih p hp, ← Φ.coord_add_first h, add_assoc, ← Pi.single_add,
        Nat.cast_succ]
  refine ⟨m, n, fun p hp => ?_⟩
  have h : 0 < (p + Pi.single 3 (n : ℝ) : Fin 4 → ℝ) 0 := by simpa
  rw [mul_smul, h1 n p hp, h2 m _ h, add_right_comm]

/-- Points of one small cube with the same image are equal. -/
theorem eq_of_coord_eq {p' : Fin 4 → ℝ} (hp : 0 < p 0) (hp' : 0 < p' 0)
    (h : Φ.coord p' = Φ.coord p) (h1 : dist p' p < 1) : p' = p := by
  obtain ⟨m, n, rfl⟩ := Φ.exists_eq_add hp hp' h
  have h2 := (dist_le_pi_dist _ _ 2).trans_lt h1
  have h3 := (dist_le_pi_dist _ _ 3).trans_lt h1
  simp only [Real.dist_eq, Pi.add_apply, Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true,
    Pi.single_eq_of_ne, add_zero, add_sub_cancel_left] at h2 h3
  have h4 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  simp [h4, h5]

theorem mfderiv_extendTime_coord (hp : 1 < p 0) (i : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) I (extendTime Φ.coord) p (Pi.single i 1) =
      ∑ j, Φ.matrix (fun k => p k.succ) i j • e j (extendTime Φ.coord p) := by
  rw [(extendTime_eventuallyEq (F := Φ.coord) hp).mfderiv_eq (I := 𝓘(ℝ, Fin 4 → ℝ)) (I' := I),
    extendTime_of_one_le hp.le]
  exact Φ.mfderiv_coord (one_pos.trans hp) i

/-- The cubes from which the loops begin. -/
def cube (t x r : ℝ) : Set (Fin 4 → ℝ) :=
  ball ![t, x, 0, 0] r

variable {t x r : ℝ}

theorem one_lt_of_mem_closure_cube (ht : 2 ≤ t) (hr : r ≤ 1 / 8) (hp : p ∈ closure (cube t x r)) :
    1 < p 0 := by
  have h1 := (dist_le_pi_dist p _ 0).trans (mem_closedBall.1 (closure_ball_subset_closedBall hp))
  have h2 : |p 0 - t| ≤ r := h1
  linarith [(abs_le.1 h2).1]

/-- **The loops** in one of the three directions which begin in a cube. -/
def loops (m : Fin 3) (x : ℝ) (ht : 2 ≤ t) (hr : r ≤ 1 / 8) : PathFamily e G where
  coord := extendTime Φ.coord
  matrix p := Φ.matrix fun k => p k.succ
  domain := {p | 1 < p 0}
  box := cube t x r
  path s := s • direction m
  element := Φ.element m
  contMDiff_coord := contMDiff_extendTime Φ.contMDiffOn_coord
  contDiff_matrix i j := (Φ.contDiff_matrix i j).comp (by fun_prop)
  det_matrix_ne_zero p := Φ.det_matrix_ne_zero _
  isOpen_domain := isOpen_lt continuous_const (continuous_apply 0)
  mfderiv_coord hp i := Φ.mfderiv_extendTime_coord hp i
  isOpen_box := isOpen_ball
  isBounded_box := isBounded_ball
  contDiff_path := contDiff_id.smul contDiff_const
  path_zero := zero_smul _ _
  deriv_path_ne_zero {s} _ := by
    have h : HasDerivAt (fun s : ℝ => s • direction m) ((1 : ℝ) • direction m) s :=
      (hasDerivAt_id s).smul_const _
    rw [h.deriv, one_smul]
    exact direction_ne_zero m
  add_path_mem {p} hp s _ := by
    show 1 < p 0 + s * direction m 0
    rw [direction_apply_zero, mul_zero, add_zero]
    exact one_lt_of_mem_closure_cube ht hr hp
  coord_add_path {p} hp := by
    have h1 := one_lt_of_mem_closure_cube ht hr (subset_closure hp)
    have h2 : (p + direction m) 0 = p 0 := by simp [direction_apply_zero]
    rw [one_smul, extendTime_of_one_le h1.le, extendTime_of_one_le (h1.le.trans_eq h2.symm),
      Φ.coord_add_direction (one_pos.trans h1)]
  injOn_coord {s} _ p hp p' hp' h := by
    have h0 : ∀ p ∈ cube t x r, 1 < (p + s • direction m) 0 := fun p hp => by
      simpa [direction_apply_zero] using one_lt_of_mem_closure_cube ht hr (subset_closure hp)
    replace h := (extendTime_of_one_le (h0 p hp).le).symm.trans
      (h.trans (extendTime_of_one_le (h0 p' hp').le))
    refine add_right_cancel (Φ.eq_of_coord_eq (one_pos.trans (h0 p' hp')) (one_pos.trans (h0 p hp))
      h ?_)
    rw [dist_add_right]
    linarith [dist_triangle_right p p' ![t, x, 0, 0], mem_ball.1 hp, mem_ball.1 hp']

end TorusStrip

end FurtherProofs.PropertyP
