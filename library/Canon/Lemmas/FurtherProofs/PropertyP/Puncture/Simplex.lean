/-
Five unit balls of Euclidean four-space about the vertices of a simplex cover a shell about the
origin.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A shell in five balls

The four basis vectors of Euclidean four-space and minus half their sum are unit vectors, and every
vector has a positive component along one of them.  So the unit balls about them cover a shell
about the origin, and any two of them meet the last one in a common point.

## Main definitions

* `FurtherProofs.PropertyP.vertex`: the five points.

## Main results

* `FurtherProofs.PropertyP.exists_norm_sub_vertex_le`: the shell is covered.
* `FurtherProofs.PropertyP.exists_norm_sub_vertex_le_of_pair`: the common points.
-/

open scoped InnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The vertices of a simplex about the origin: the basis vectors and minus half their sum. -/
def vertex : Option (Fin 4) → EuclideanSpace ℝ (Fin 4)
  | some i => EuclideanSpace.single i 1
  | none => WithLp.toLp 2 fun _ => -(1 / 2)

theorem inner_vertex_some (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    ⟪x, vertex (some i)⟫_ℝ = x i := by
  simp [vertex, EuclideanSpace.inner_single_right]

theorem inner_vertex_none (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, vertex none⟫_ℝ = -(1 / 2) * ∑ i, x i := by
  simp [vertex, PiLp.inner_apply, Finset.mul_sum]

theorem norm_vertex (i : Option (Fin 4)) : ‖vertex i‖ = 1 := by
  cases i with
  | some i => simp [vertex]
  | none =>
    rw [vertex, EuclideanSpace.norm_eq]
    norm_num

theorem norm_sub_vertex_sq (x : EuclideanSpace ℝ (Fin 4)) (i : Option (Fin 4)) :
    ‖x - vertex i‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, vertex i⟫_ℝ + 1 := by
  rw [norm_sub_sq_real, norm_vertex, one_pow]

/-- Every vector has a positive component along one of the vertices. -/
theorem exists_le_inner_vertex (x : EuclideanSpace ℝ (Fin 4)) :
    ∃ i, ‖x‖ / 6 ≤ ⟪x, vertex i⟫_ℝ := by
  by_contra! h
  set m := ‖x‖ / 6
  have h0 := h none
  rw [inner_vertex_none, Fin.sum_univ_four] at h0
  have h1 := h (some 0)
  have h2 := h (some 1)
  have h3 := h (some 2)
  have h4 := h (some 3)
  rw [inner_vertex_some] at h1 h2 h3 h4
  have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp
  have hm : ‖x‖ = 6 * m := by ring
  have hm0 : 0 ≤ m := by positivity
  rw [hm] at hx
  nlinarith

/-- The balls of radius slightly less than one about the vertices cover a shell. -/
theorem exists_norm_sub_vertex_le {x : EuclideanSpace ℝ (Fin 4)} (h₁ : 1 / 8 ≤ ‖x‖)
    (h₂ : ‖x‖ ≤ 5 / 24) : ∃ i, ‖x - vertex i‖ ≤ 99 / 100 := by
  obtain ⟨i, hi⟩ := exists_le_inner_vertex x
  refine ⟨i, abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2⟩
  rw [norm_sub_vertex_sq]
  nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)]

/-- The balls about two of the first four vertices meet the ball about the last vertex in a common
point. -/
theorem exists_norm_sub_vertex_le_of_pair (i j : Fin 4) : ∃ z : EuclideanSpace ℝ (Fin 4),
    ‖z - vertex (some i)‖ ≤ 97 / 100 ∧ ‖z - vertex (some j)‖ ≤ 97 / 100 ∧
      ‖z - vertex none‖ ≤ 97 / 100 := by
  set z : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun k => if k = i ∨ k = j then 1 / 10 else -(1 / 5)
  have key (k : Option (Fin 4)) (h : ‖z‖ ^ 2 - 2 * ⟪z, vertex k⟫_ℝ ≤ -(7 / 100)) :
      ‖z - vertex k‖ ≤ 97 / 100 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [norm_sub_vertex_sq]
    linarith
  refine ⟨z, key _ ?_, key _ ?_, key _ ?_⟩
  · rw [inner_vertex_some, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [z] <;> norm_num
  · rw [inner_vertex_some, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [z] <;> norm_num
  · rw [inner_vertex_none, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [z] <;> norm_num

end FurtherProofs.PropertyP
