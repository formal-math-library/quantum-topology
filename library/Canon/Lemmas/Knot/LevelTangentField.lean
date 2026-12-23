/-
A vector field tangent to a two-sided surface and to the levels of the first coordinate.
-/
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Knot.OrientedSpanNormal

/-!
# The level tangent field of a two-sided surface

Let `F` be a compact smooth surface of `ℝ³` with edge `C` and with a continuous field `ν` of unit
normals.  The field `ν` is the restriction to `F` of a smooth vector field `N` of `ℝ³`
(`Knot.exists_contDiff_normal_of_charts`).  The vector field `(0, -N₂, N₁)`, cut off by a smooth
bump function that is `1` on a ball containing `F`, is smooth with compact support; it is tangent
to the planes `x₀ = c` and, along `F`, orthogonal to `ν`, hence tangent to `F`.  At a point of
`F` where the plane through the point is transverse to `F`, the normal `ν` is not parallel to the
first coordinate axis, so the field does not vanish there.

## Main statement

* `Knot.exists_levelTangentField`: the smooth compactly supported field that is tangent to the
  surface and to the levels of the first coordinate, and does not vanish at the points of a level
  transverse to the surface.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- At a point `p` of a surface `F` with a field `ν` of unit normals, if some curve of `F` starts
at `p` with a velocity that leaves the plane through `p` on which the first coordinate is
constant, then the second and the third coordinate of `ν p` do not both vanish. -/
theorem IsUnitNormal.coord_ne_zero_of_isVelocityIn {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal F ν)
    {p w : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) (hw : IsVelocityIn F p w) (hw0 : w 0 ≠ 0) :
    ν p 1 ≠ 0 ∨ ν p 2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨γ, h0, hγ, hd⟩ := hw
  have h := hν.inner_eq_zero γ w hγ hd
  rw [h0, PiLp.inner_apply, Fin.sum_univ_three, hcon.1, hcon.2, inner_zero_left, inner_zero_left,
    add_zero, add_zero, Real.inner_apply] at h
  have h0' : ν p 0 = 0 := (mul_eq_zero.1 h).resolve_right hw0
  have hz : ν p = 0 := by
    ext i
    fin_cases i
    · exact h0'
    · exact hcon.1
    · exact hcon.2
  have h1 := hν.norm_eq_one p hp
  rw [hz, norm_zero] at h1
  exact zero_ne_one h1

/-- A compact two-sided surface with edge has a smooth compactly supported vector field that is
tangent to the levels of the first coordinate and to the surface, and that does not vanish at the
points of a level transverse to the surface.  Here the surface `F` is a smooth surface without
boundary near its points off `C` and a smooth surface with boundary curve `C` near the points of
`C`, the field `ν` is a continuous field of unit normals along `F`, and the level `x₀ = c` is
transverse to `F`: at each point of `F` on it some curve of `F` starts with a velocity that leaves
the plane. -/
theorem exists_levelTangentField {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hFc : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : IsUnitNormal F ν) {c : ℝ}
    (hreg : ∀ p ∈ F, p 0 = c → ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0) :
    ∃ V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ V ∧
      HasCompactSupport V ∧ (∀ q, V q 0 = 0) ∧
      (∀ q ∈ F, inner ℝ (ν q) (V q) = 0) ∧ ∀ p ∈ F, p 0 = c → V p ≠ 0 := by
  -- a smooth extension of the normal field
  obtain ⟨N, hN, hNF⟩ := exists_contDiff_normal_of_charts hFc.isClosed hint hedge
    hν.continuousOn hν.norm_eq_one hν.inner_eq_zero
  -- a smooth bump function that is `1` on a ball containing the surface
  obtain ⟨R, hR⟩ := hFc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  have hR1 : (0 : ℝ) < max R 1 := lt_of_lt_of_le one_pos (le_max_right R 1)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨max R 1, max R 1 + 1, hR1, by linarith⟩
  have hχF : ∀ q ∈ F, χ q = 1 := fun q hq =>
    χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hq))
  -- the field `(0, -N₂, N₁)`
  have hW : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[0, -(N q 2), N q 1] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (contDiff_euclidean.1 hN 2).neg
    · exact contDiff_euclidean.1 hN 1
  refine ⟨fun q => χ q • (!₂[0, -(N q 2), N q 1] : EuclideanSpace ℝ (Fin 3)),
    χ.contDiff.smul hW, χ.hasCompactSupport.smul_right, fun q => by simp, fun q hq => ?_,
    fun p hp hpc hV => ?_⟩
  · have h : inner ℝ (ν q) (!₂[0, -(ν q 2), ν q 1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [inner_smul_right, hNF q hq, h, mul_zero]
  · obtain ⟨w, hw, hw0⟩ := hreg p hp hpc
    have hV' : (!₂[0, -(ν p 2), ν p 1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
      have h := hV
      simp only [hχF p hp, one_smul, hNF p hp] at h
      exact h
    have h1 : ν p 2 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hV'
      simpa using h
    have h2 : ν p 1 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hV'
      simpa using h
    rcases hν.coord_ne_zero_of_isVelocityIn hp hw hw0 with h | h
    · exact h h2
    · exact h h1

end Knot
