/-
The cusps of octahedral splittings are tori.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.OctahedralEdges
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Flattening
import Canon.Lemmas.Links3.Proofs.ThreeDIndex.FlatLinks

/-!
# Angles and torus cusps

An oriented ideal triangulation has torus cusps as soon as its tetrahedra have angles that add up to
`π` in every truncation triangle and to `2π` around every edge: the angles of the triangles at a
cusp, counted by triangles and by vertices, give the Euler characteristic zero.  So the cusps of an
octahedral splitting of a fundamental shadow link complement are tori.

## Main results

* `TuraevViro.GluedTetrahedra.IsOrientedIdeal.isTorusCusped_of_sum_eq`.
* `FundamentalShadowLink.IsOctahedralSplitting.isTorusCusped`.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Two opposite edges of a tetrahedron have every vertex once. -/
theorem sum_discsAtEdge (tri : T.Tet → Fin 4 → ℤ) (t : T.Tet) (j : Fin 3) :
    ∑ s with TetEdge.parameterIndex s = j, discsAtEdge tri 0 t s = ∑ a, tri t a := by
  simp only [discsAtEdge, Pi.zero_apply, sum_const_zero, sub_zero, add_zero]
  have h : ∀ j : Fin 3, ∃ s s' : TetEdge, s ≠ s' ∧
      ({s | s.parameterIndex = j} : Finset TetEdge) = {s, s'} ∧ Disjoint s.1 s'.1 ∧
        s.1 ∪ s'.1 = univ := by
    decide +kernel
  obtain ⟨s, s', hs, hj, hd, hu⟩ := h j
  rw [hj, sum_pair hs, ← sum_union hd, hu]

/-- **Angles make the cusps tori.**  An oriented ideal triangulation has torus cusps if its
tetrahedra have angles, the same at opposite edges, that add up to `π` in every truncation triangle
and to `2π` around every edge. -/
theorem IsOrientedIdeal.isTorusCusped_of_sum_eq (hT : T.IsOrientedIdeal) (θ : T.Tet → Fin 3 → ℝ)
    (hθ : ∀ t, ∑ j, θ t j = Real.pi)
    (he : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * θ t j = 2 * Real.pi) : T.IsTorusCusped := by
  refine Published3.Links.isTorusCusped_iff_hasFlatLinks.2 ⟨hT, fun c v w _ hw => ?_⟩
  have h (t : T.Tet) (j : Fin 3) :
      ∑ e, (w e : ℝ) * (T.edgeCount e t j : ℝ) = ∑ a, (v t a : ℝ) := by
    have := sum_mul_edgeCount_eq_sum_tetEdge w t j
    simp only [hw, sum_discsAtEdge] at this
    exact_mod_cast this
  have key : 2 * Real.pi * ∑ e, (w e : ℝ) = Real.pi * ∑ t, ∑ a, (v t a : ℝ) := by
    calc 2 * Real.pi * ∑ e, (w e : ℝ) =
        ∑ e, ∑ t, ∑ j, (w e : ℝ) * (T.edgeCount e t j : ℝ) * θ t j := by
          rw [mul_sum]
          refine sum_congr rfl fun e _ => ?_
          rw [← he e, mul_comm, mul_sum]
          exact sum_congr rfl fun t _ => by
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by ring
      _ = ∑ t, ∑ j, (∑ a, (v t a : ℝ)) * θ t j := by
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun j _ => by rw [← h t j, sum_mul]
      _ = Real.pi * ∑ t, ∑ a, (v t a : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun t _ => by rw [← mul_sum, hθ, mul_comm]
  have : (2 * ∑ e, (w e : ℝ)) = ∑ t, ∑ a, (v t a : ℝ) := by
    have := Real.pi_ne_zero
    field_simp at key
    linarith
  simp only [eulerTwice, Pi.zero_apply, sum_const_zero, mul_zero, add_zero]
  exact sub_eq_zero.2 (by exact_mod_cast this)

end TuraevViro.GluedTetrahedra

open TuraevViro GluedTetrahedra

/-- **The cusps of an octahedral splitting are tori.** -/
theorem FundamentalShadowLink.IsOctahedralSplitting.isTorusCusped {g : ℕ}
    {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {z : T.Tet → ℂ} (h : D.IsOctahedralSplitting T z) : T.IsTorusCusped := by
  obtain ⟨O⟩ := SpineCalculus.exists_octahedralData D T h
  refine h.1.isTorusCusped_of_sum_eq (fun t j => (UpperHalfSpace.edgeParameters (z t) j).arg)
    (fun t => sum_arg_edgeParameters ?_) O.sum_arg
  rw [O.shape]
  generalize TetEdge.parameterIndex _ = j
  fin_cases j <;> simp [rightAngleShape]

end
