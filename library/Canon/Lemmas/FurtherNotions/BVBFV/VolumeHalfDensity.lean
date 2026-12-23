/-
Half-densities of a vector space are square roots of volumes.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volumes and half-densities

On a graded space with one part, of even degree, the square root of the volume of the parallelepiped
that a basis spans is a half-density, for every translation invariant measure: half-densities are
square roots of densities.

## Main results

* `FurtherNotions.OddSymplectic.isHalfDensity_sqrt_measure`
-/

noncomputable section

namespace FurtherNotions.OddSymplectic

open BVBFV MeasureTheory Module

variable {V : ℤ → Type*} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- **A half-density is the square root of a density**: on a vector space, as the part of even
degree `p` of a graded space without other parts, the square root of the volume of the
parallelepiped of a basis is a half-density. -/
theorem isHalfDensity_sqrt_measure {p : ℤ} (hp : Even p) (h : ∀ g ≠ p, Subsingleton (V g))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (φ : V p ≃ₗ[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsHalfDensity fun e : GradedBasis V =>
      (μ (parallelepiped fun i => φ (e p i))).toReal ^ (1 / 2 : ℝ) := by
  intro e e'
  let b := (e p).map φ
  let b' := (e' p).map φ
  have hdet : LinearMap.det (b.constr ℕ b') = (e p).det (e' p) := by
    rw [← LinearMap.det_toMatrix b, ← Basis.toMatrix_eq_toMatrix_constr, ← Basis.det_apply,
      Basis.det_map]
    exact congrArg _ (funext fun i => by simp [b'])
  have himage : parallelepiped (fun i => φ (e' p i)) =
      b.constr ℕ b' '' parallelepiped (fun i => φ (e p i)) := by
    rw [image_parallelepiped]
    refine congrArg _ (funext fun i => ?_)
    exact ((b.constr_basis ℕ b' i).trans (by simp [b'])).symm
  have hber : berezinian e e' = (e p).det (e' p) := by
    rw [berezinian_eq_prod e e' (s := {p}) fun g hg => ?_, Finset.prod_singleton,
      Int.negOnePow_even p hp]
    · simp
    · by_contra hne
      exact not_nontrivial_iff_subsingleton.2 (h g (by simpa using hne)) hg
  beta_reduce
  rw [smul_eq_mul, himage, Measure.addHaar_image_linearMap, hdet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Real.mul_rpow (abs_nonneg _) ENNReal.toReal_nonneg, hber]

end FurtherNotions.OddSymplectic

end
