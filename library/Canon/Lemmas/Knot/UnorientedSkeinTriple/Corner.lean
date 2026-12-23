/-
The right-handed third of a turn about each corner of the tetrahedron.
-/
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Basic

/-!
# The third of a turn about each corner of the tetrahedron

The cyclic order of the three pairs of opposite edges of the tetrahedron is given by the
right-handed third of a turn about a corner, for the axis that points from the corner to the
centre of the ball.  This file shows that it does not depend on the corner.

The rotation by the angle `θ` about a unit vector `u` of `ℝ³`, by the right-hand rule, takes `p`
to `cos θ • p + sin θ • (u × p) + (1 - cos θ) ⟪u, p⟫ • u` (the formula of Rodrigues).

## Main results

* `Knot.rotation_tetraVertex`: the right-handed third of a turn about the axis from the vertex
  `j` to the centre fixes this vertex and permutes the other three vertices cyclically.
* `Knot.image_pairing_of_rotation`, `Knot.image_skeinPicture_of_rotation`: the right-handed
  third of a turn about the axis from any vertex to the centre takes the first pair of opposite
  edges to the second, the second to the third and the third to the first, as `Knot.thirdTurn`
  does.
-/

open Set Metric

noncomputable section

namespace Knot

/-- **The right-handed third of a turn about the axis from a vertex to the centre permutes the
vertices.**  For the vertex `0` it takes the vertex `1` to `3`, `3` to `2` and `2` to `1`; for
the vertex `1` it takes `0` to `2`, `2` to `3` and `3` to `0`; for the vertex `2` it takes `0`
to `3`, `3` to `1` and `1` to `0`; for the vertex `3` it takes `0` to `1`, `1` to `2` and `2`
to `0`. -/
theorem rotation_tetraVertex (j i : Fin 4) :
    Real.cos (2 * Real.pi / 3) • tetraVertex i +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2
            (crossProduct (WithLp.ofLp (-tetraVertex j)) (WithLp.ofLp (tetraVertex i))) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-tetraVertex j) (tetraVertex i)) •
          -tetraVertex j =
      tetraVertex (![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]] j i) := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hne : √3 ≠ 0 := by positivity
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hc, hs]
  fin_cases j <;> fin_cases i <;> ext c <;> fin_cases c <;>
    simp [tetraVertex, crossProduct, inner, Fin.sum_univ_three] <;> field_simp <;>
    first | ring1 | (ring_nf; linarith [hsq])

/-- **The cyclic order does not depend on the corner.**  Let `R` be the right-handed third of a
turn about the axis from the vertex `j` of the tetrahedron to the centre: the rotation by the
angle `2π/3` about the unit vector `-tetraVertex j`, in the form of Rodrigues.  Then `R` takes
the pair of opposite edges `v₀v₁`, `v₂v₃` to the pair `v₀v₃`, `v₁v₂`, this one to the pair
`v₀v₂`, `v₃v₁`, and this one to the first pair, as the third of a turn `Knot.thirdTurn` about
the vertex `0` does. -/
theorem image_pairing_of_rotation (j : Fin 4)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : ∀ p, R p =
      Real.cos (2 * Real.pi / 3) • p +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp (-tetraVertex j)) (WithLp.ofLp p)) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-tetraVertex j) p) • -tetraVertex j) :
    R '' tetraEdgePair = thirdTurn '' tetraEdgePair ∧
      R '' (thirdTurn '' tetraEdgePair) = thirdTurn '' (thirdTurn '' tetraEdgePair) ∧
      R '' (thirdTurn '' (thirdTurn '' tetraEdgePair)) = tetraEdgePair := by
  have hv : ∀ i, R (tetraVertex i) =
      tetraVertex (![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]] j i) :=
    fun i => by rw [hR, rotation_tetraVertex]
  have hseg : ∀ a b : EuclideanSpace ℝ (Fin 3), R '' segment ℝ a b = segment ℝ (R a) (R b) :=
    image_segment_linearIsometryEquiv R
  rw [image_thirdTurn_image_thirdTurn_tetraEdgePair, image_thirdTurn_tetraEdgePair, tetraEdgePair,
    image_union, image_union, image_union, hseg, hseg, hseg, hseg, hseg, hseg, hv, hv, hv, hv]
  fin_cases j
  · refine ⟨?_, ?_, ?_⟩
    · show segment ℝ (tetraVertex 0) (tetraVertex 3) ∪
        segment ℝ (tetraVertex 1) (tetraVertex 2) = _
      rfl
    · show segment ℝ (tetraVertex 0) (tetraVertex 2) ∪
        segment ℝ (tetraVertex 3) (tetraVertex 1) = _
      rfl
    · show segment ℝ (tetraVertex 0) (tetraVertex 1) ∪
        segment ℝ (tetraVertex 2) (tetraVertex 3) = _
      rfl
  · refine ⟨?_, ?_, ?_⟩
    · show segment ℝ (tetraVertex 2) (tetraVertex 1) ∪
        segment ℝ (tetraVertex 3) (tetraVertex 0) = _
      rw [segment_symm ℝ (tetraVertex 2) (tetraVertex 1),
        segment_symm ℝ (tetraVertex 3) (tetraVertex 0),
        union_comm]
    · show segment ℝ (tetraVertex 2) (tetraVertex 0) ∪
        segment ℝ (tetraVertex 1) (tetraVertex 3) = _
      rw [segment_symm ℝ (tetraVertex 2) (tetraVertex 0),
        segment_symm ℝ (tetraVertex 1) (tetraVertex 3)]
    · show segment ℝ (tetraVertex 2) (tetraVertex 3) ∪
        segment ℝ (tetraVertex 0) (tetraVertex 1) = _
      exact union_comm _ _
  · refine ⟨?_, ?_, ?_⟩
    · show segment ℝ (tetraVertex 3) (tetraVertex 0) ∪
        segment ℝ (tetraVertex 2) (tetraVertex 1) = _
      rw [segment_symm ℝ (tetraVertex 3) (tetraVertex 0),
        segment_symm ℝ (tetraVertex 2) (tetraVertex 1)]
    · show segment ℝ (tetraVertex 3) (tetraVertex 1) ∪
        segment ℝ (tetraVertex 0) (tetraVertex 2) = _
      exact union_comm _ _
    · show segment ℝ (tetraVertex 3) (tetraVertex 2) ∪
        segment ℝ (tetraVertex 1) (tetraVertex 0) = _
      rw [segment_symm ℝ (tetraVertex 3) (tetraVertex 2),
        segment_symm ℝ (tetraVertex 1) (tetraVertex 0),
        union_comm]
  · refine ⟨?_, ?_, ?_⟩
    · show segment ℝ (tetraVertex 1) (tetraVertex 2) ∪
        segment ℝ (tetraVertex 0) (tetraVertex 3) = _
      exact union_comm _ _
    · show segment ℝ (tetraVertex 1) (tetraVertex 3) ∪
        segment ℝ (tetraVertex 2) (tetraVertex 0) = _
      rw [segment_symm ℝ (tetraVertex 1) (tetraVertex 3),
        segment_symm ℝ (tetraVertex 2) (tetraVertex 0),
        union_comm]
    · show segment ℝ (tetraVertex 1) (tetraVertex 0) ∪
        segment ℝ (tetraVertex 3) (tetraVertex 2) = _
      rw [segment_symm ℝ (tetraVertex 1) (tetraVertex 0),
        segment_symm ℝ (tetraVertex 3) (tetraVertex 2)]

/-- **The cyclic order of the pictures does not depend on the corner.**  The right-handed third
of a turn `R` about the axis from the vertex `j` of the tetrahedron to the centre, the rotation
by the angle `2π/3` about the unit vector `-tetraVertex j` in the form of Rodrigues, takes the
picture of the link with the index `i` to the picture of the link with the index `i - 1`. -/
theorem image_skeinPicture_of_rotation (j : Fin 4)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : ∀ p, R p =
      Real.cos (2 * Real.pi / 3) • p +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp (-tetraVertex j)) (WithLp.ofLp p)) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-tetraVertex j) p) • -tetraVertex j)
    (i : ZMod 3) : R '' skeinPicture i = skeinPicture (i - 1) := by
  obtain ⟨h₂, h₁, h₀⟩ := image_pairing_of_rotation j R hR
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

end Knot
