import Canon.Lemmas.Kirby.ProjectivePlane
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The tubes of `CP² # CP̄²`

The sum at the point `[0 : 0 : 1]` of the projective plane with itself, the second copy with the
opposite orientation, is the union of two tubes: the lines through the point over the discs
`y ≠ 0` and `x ≠ 0` of lines, each completed by the exceptional point in the second summand.  The
gluing is the rotation of the sphere about its third axis.

## Main definitions

* `Kirby.ProjectivePlane.affinePoint i q z`: the point with affine coordinates `(q, z)`.
* `Kirby.ProjectivePlane.lineTube u₁ u₂ i`: the tube over the disc of lines in the chart `i`.
-/

open Set Function Metric Module

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.Kirby.ProjectivePlane

open _root_.Kirby _root_.Kirby.ProjectivePlane

/-- The homogeneous coordinates in the chart `0`. -/
theorem vec_zero (q : ℂ × ℂ) : vec 0 q = ![1, q.1, q.2] := by
  funext k
  fin_cases k <;> rfl

/-- The homogeneous coordinates in the chart `1`. -/
theorem vec_one (q : ℂ × ℂ) : vec 1 q = ![q.1, 1, q.2] := by
  funext k
  fin_cases k <;> rfl

/-- The homogeneous coordinates in the chart `2`. -/
theorem vec_two (q : ℂ × ℂ) : vec 2 q = ![q.1, q.2, 1] := by
  funext k
  fin_cases k <;> rfl

/-- The last homogeneous coordinate in the first two charts is the second affine one. -/
theorem vec_last {i : Fin 3} (hi : i ≠ 2) (q : ℂ × ℂ) : vec i q 2 = q.2 := by
  fin_cases i
  · exact congrFun (vec_zero q) 2
  · exact congrFun (vec_one q) 2
  · exact absurd rfl hi

/-- The centre of the chart `2` is in neither of the other charts. -/
theorem chartInv_two_zero_notMem {i : Fin 3} (hi : i ≠ 2) : chartInv 2 0 ∉ affine i := by
  rw [chartInv, mk_mem_affine]
  simp only [map_zero, vec_two, not_not]
  fin_cases i <;> first | rfl | exact absurd rfl hi

/-- An affine chart as a partial diffeomorphism defined everywhere. -/
def chartDiffeo (i : Fin 3) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ProjectivePlane ∞ where
  toPartialEquiv := (chart i).symm.toPartialEquiv
  open_source := (chart i).symm.open_source
  open_target := (chart i).symm.open_target
  contMDiffOn_toFun := (contMDiff_chartInv i).contMDiffOn
  contMDiffOn_invFun _ hp := (contMDiffAt_chartFun hp).contMDiffWithinAt

/-- The affine parametrisations are local diffeomorphisms. -/
theorem isLocalDiffeomorph_chartInv (i : Fin 3) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (chartInv i) := fun x =>
  ⟨chartDiffeo i, mem_univ x, fun _ _ => rfl⟩

end FurtherProofs.DInvariant.Kirby.ProjectivePlane
