/-
The edgewise subdivision by midpoints.
-/
import Canon.Lemmas.Links2.EdgewiseSubdivision.Schemes

/-!
# The edgewise subdivision by midpoints

For `k = 2` the edgewise subdivision cuts a triangle into four triangles and a tetrahedron into
eight tetrahedra.
-/

open Finset

namespace Published2.EdgewiseSubdivision

variable {V P A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] [AddCommGroup A]

private theorem term_eq {d : ℕ} (f : (Fin (d + 1) → P) → A) (v : Fin (d + 1) → P)
    {s : Fin d → Fin 2} (ε : SignType) (χ : Fin 2 → Fin (d + 1) → Fin (d + 1)) (w : Fin (d + 1) → P)
    (hs : ofRows s = χ) (hε : orientation χ = ε)
    (hw : ∀ j, midpoint ℝ (v (χ 0 j)) (v (χ 1 j)) = w j) :
    (orientation (ofRows s) : ℤ) • f (simplex (ofRows s) v) = (ε : ℤ) • f w := by
  rw [hs, hε, show simplex χ v = w from funext fun j => (simplex_two χ v j).trans (hw j)]

/-- A triangle is cut into the three triangles at its corners and the triangle of the midpoints of
its edges, which has the opposite orientation. -/
theorem pullback_two_triangle (f : (Fin 3 → P) → A) (v : Fin 3 → P)
    {m : Fin 3 → Fin 3 → P} (hm : ∀ i j, m i j = midpoint ℝ (v i) (v j)) :
    pullback 2 f v =
      f ![v 0, m 0 1, m 0 2] + f ![m 0 1, v 1, m 1 2] + f ![m 0 2, m 1 2, v 2] -
      f ![m 0 1, m 0 2, m 1 2] := by
  have h : (univ : Finset (Fin 2 → Fin 2)) = {![1, 1], ![0, 1], ![0, 0], ![1, 0]} := by decide
  rw [pullback_eq_sum, h]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton,
    term_eq f v 1 ![![0, 0, 0], ![0, 1, 2]] ![v 0, m 0 1, m 0 2]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v 1 ![![0, 1, 1], ![1, 1, 2]] ![m 0 1, v 1, m 1 2]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v 1 ![![0, 1, 2], ![2, 2, 2]] ![m 0 2, m 1 2, v 2]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v (-1) ![![0, 0, 1], ![1, 2, 2]] ![m 0 1, m 0 2, m 1 2]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm])]
  simp
  abel

/-- A tetrahedron is cut into the four tetrahedra at its corners and four tetrahedra that make up
the octahedron of the midpoints, around the diagonal between the midpoints of the edges `0 2` and
`1 3`. -/
theorem pullback_two_tetrahedron (f : (Fin 4 → P) → A) (v : Fin 4 → P)
    {m : Fin 4 → Fin 4 → P} (hm : ∀ i j, m i j = midpoint ℝ (v i) (v j)) :
    pullback 2 f v =
      f ![v 0, m 0 1, m 0 2, m 0 3] + f ![m 0 1, v 1, m 1 2, m 1 3] +
      f ![m 0 2, m 1 2, v 2, m 2 3] + f ![m 0 3, m 1 3, m 2 3, v 3] +
      f ![m 0 1, m 0 2, m 0 3, m 1 3] + f ![m 0 2, m 0 3, m 1 3, m 2 3] -
      f ![m 0 1, m 0 2, m 1 2, m 1 3] - f ![m 0 2, m 1 2, m 1 3, m 2 3] := by
  have h : (univ : Finset (Fin 3 → Fin 2)) =
      {![1, 1, 1], ![0, 1, 1], ![0, 0, 1], ![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1],
        ![0, 1, 0]} := by
    decide
  rw [pullback_eq_sum, h]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton,
    term_eq f v 1 ![![0, 0, 0, 0], ![0, 1, 2, 3]] ![v 0, m 0 1, m 0 2, m 0 3]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v 1 ![![0, 1, 1, 1], ![1, 1, 2, 3]] ![m 0 1, v 1, m 1 2, m 1 3]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v 1 ![![0, 1, 2, 2], ![2, 2, 2, 3]] ![m 0 2, m 1 2, v 2, m 2 3]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v 1 ![![0, 1, 2, 3], ![3, 3, 3, 3]] ![m 0 3, m 1 3, m 2 3, v 3]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v 1 ![![0, 0, 0, 1], ![1, 2, 3, 3]] ![m 0 1, m 0 2, m 0 3, m 1 3]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v 1 ![![0, 0, 1, 2], ![2, 3, 3, 3]] ![m 0 2, m 0 3, m 1 3, m 2 3]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v (-1) ![![0, 0, 1, 1], ![1, 2, 2, 3]] ![m 0 1, m 0 2, m 1 2, m 1 3]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm]),
    term_eq f v (-1) ![![0, 1, 1, 2], ![2, 2, 3, 3]] ![m 0 2, m 1 2, m 1 3, m 2 3]
      (by decide) (by decide) (by simp [Fin.forall_fin_succ, hm])]
  simp
  abel

end Published2.EdgewiseSubdivision
