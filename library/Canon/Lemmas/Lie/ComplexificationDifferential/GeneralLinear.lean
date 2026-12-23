/-
Invertible complex matrices as the points of the general linear group.
-/
import Canon.Lemmas.Lie.ComplexificationDifferential.Bracket
import Canon.Lemmas.Lie.ComplexificationDifferential.Torus
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGroup.GeneralLinearHopf
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The points of the general linear group as a Lie group

The invertible complex matrices are a real Lie group and the points of `GL_n`.  The functions on
`GL_n` are smooth on them, and the differential at the identity takes a matrix to the derivation
whose values at the coordinates are its entries.

## Main definition

* `GeneralLinearPoints.pointHom n`: an invertible matrix as a point of `GL_n`.

## Main results

* `GeneralLinearPoints.contMDiff_pointHom`: functions on `GL_n` are smooth.
* `GeneralLinearPoints.toForm_entry`: the values of the differential at the coordinates.
* `GeneralLinearPoints.toForm_lie_entry`: those of the differential of a bracket.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open HopfAlgebra SatakeTheory.RankOne.Module.GeneralLinearBasis
  SatakeTheory.RankOne.HopfAlgebra.GeneralLinearQuotient

noncomputable section

namespace GeneralLinearPoints

variable {n : ℕ}

/-- An invertible matrix as a point of `GL_n`. -/
def pointHom (n : ℕ) : (Matrix (Fin n) (Fin n) ℂ)ˣ →* WithConv (CoordRing ℂ n →ₐ[ℂ] ℂ) :=
  (pointsMulEquiv ℂ n ℂ).symm.toMonoidHom

/-- The value of a point at a polynomial in the entries of a matrix and its inverse. -/
theorem pointHom_mk (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (p : EntryPoly ℂ n) :
    (pointHom n U).ofConv (Ideal.Quotient.mk _ p) = evalAt U p := by
  have h : points ℂ n ℂ (pointHom n U).ofConv = U := (pointsMulEquiv ℂ n ℂ).apply_symm_apply U
  rw [← (points ℂ n ℂ).symm_apply_apply (pointHom n U).ofConv, h]
  rfl

/-- The value of a point at a coordinate. -/
theorem pointHom_entry (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (i j : Fin n) :
    (pointHom n U).ofConv (entry ℂ n i j) = (U : Matrix (Fin n) (Fin n) ℂ) i j :=
  (pointHom_mk U _).trans (by simp [evalAt])

/-- The functions on `GL_n` are smooth on the invertible matrices. -/
theorem contMDiff_pointHom (f : CoordRing ℂ n) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, ℂ) ∞
      fun U : (Matrix (Fin n) (Fin n) ℂ)ˣ => (pointHom n U).ofConv f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  simp only [pointHom_mk]
  have hentry : ∀ i j, ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, ℂ) ∞
      fun U : (Matrix (Fin n) (Fin n) ℂ)ˣ => (U : Matrix (Fin n) (Fin n) ℂ) i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contMDiff.comp
      Units.contMDiff_val
  induction p using MvPolynomial.induction_on with
  | C a => simpa [evalAt] using contMDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p x hp =>
    simp only [map_mul]
    refine (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hp.prodMk_space ?_)
    obtain ⟨_ | _, i, j⟩ := x
    · simpa [evalAt] using hentry i j
    · exact ((hentry i j).comp (contMDiff_inv _ _)).congr fun U => by simp [evalAt]

variable {δ : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)ˣ →ₗ[ℝ]
  PointDerivation ℂ (CoordRing ℂ n)}

/-- The differential takes a matrix to the derivation with its entries as values. -/
theorem toForm_entry (h : IsDifferential 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (pointHom n) δ)
    (Z : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (i j : Fin n) : PointDerivation.toForm ℂ (CoordRing ℂ n) (δ Z) (entry ℂ n i j) =
      (show Matrix (Fin n) (Fin n) ℂ from Z) i j := by
  obtain ⟨D, hD, e⟩ := h (entry ℂ n i j)
  have h1 := ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt
    (x := ((1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))).hasMFDerivAt.comp
    (1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) MultiplicativeGroup.hasMFDerivAt_val
  rw [e, hasMFDerivAt_unique hD (h1.congr_of_eventuallyEq (.of_forall fun U =>
    pointHom_entry U i j))]
  rfl

/-- The bracket of the Lie group goes to the commutator of matrices. -/
theorem toForm_lie_entry (h : IsDifferential 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (pointHom n) δ)
    (Z W : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (i j : Fin n) : PointDerivation.toForm ℂ (CoordRing ℂ n) (δ ⁅Z, W⁆) (entry ℂ n i j) =
      ((show Matrix (Fin n) (Fin n) ℂ from Z) * (show Matrix (Fin n) (Fin n) ℂ from W) -
        (show Matrix (Fin n) (Fin n) ℂ from W) * show Matrix (Fin n) (Fin n) ℂ from Z) i j := by
  have hconv : ∀ Z W, (WithConv.toConv (PointDerivation.toForm ℂ (CoordRing ℂ n) (δ Z)) *
      WithConv.toConv (PointDerivation.toForm ℂ (CoordRing ℂ n) (δ W))) (entry ℂ n i j) =
      ((show Matrix (Fin n) (Fin n) ℂ from Z) * show Matrix (Fin n) (Fin n) ℂ from W) i j :=
    fun Z W => by
      rw [LinearMap.convMul_apply, SatakeTheory.RankOne.HopfAlgebra.comul_entry, map_sum, map_sum,
        Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => congrArg₂ (· * ·) (toForm_entry h Z i l)
        (toForm_entry h W l j)
  rw [h.map_lie contMDiff_pointHom, PointDerivation.toForm_lie, hconv, hconv]
  rfl

end GeneralLinearPoints

end
