/-
The variation of parallel transport in a group of unitary elements of an algebra.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.UnitaryEquation
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LoopCalculus

/-!
# Variations of parallel transport, by variation of constants

In a C⋆-algebra, for a unitary solution `h` of `h' = h a` the variation in the direction `α` is
`h⁻¹ (∫₀ᵗ h α h⁻¹) h`.

## Main results

* `QuasiHamiltonian.isVariation_integral`: the variation.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace QuasiHamiltonian

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {a h α : ℝ → A}

variable (A) in
/-- The commutator as a bilinear map. -/
abbrev commutatorMap : A →L[ℝ] A →L[ℝ] A :=
  ContinuousLinearMap.mul ℝ A - (ContinuousLinearMap.mul ℝ A).flip

omit [FiniteDimensional ℝ A] in
/-- The derivative of `h⁻¹ X h` for a unitary solution `h` of `h' = h a`. -/
theorem hasDerivAt_star_mul_mul (ha : ∀ t, star (a t) = -a t)
    (hh : ∀ t, HasDerivAt h (h t * a t) t) {X : ℝ → A} {X' : A} {t : ℝ}
    (hX : HasDerivAt X X' t) :
    HasDerivAt (fun r => star (h r) * X r * h r)
      (star (h t) * X' * h t - (a t * (star (h t) * X t * h t) - star (h t) * X t * h t * a t))
      t := by
  refine (((hh t).star.mul hX).mul (hh t)).congr_deriv ?_
  rw [star_mul, ha]
  simp only [Pi.mul_apply, add_mul, neg_mul, mul_assoc]
  abel

/-- **Variation of constants.** -/
theorem isVariation_integral (ha : ∀ t, star (a t) = -a t)
    (hu : ∀ t, h t ∈ unitary A) (hh : ∀ t, HasDerivAt h (h t * a t) t) (hα : Continuous α) :
    IsVariation (commutatorMap A) a α
      fun t => star (h t) * (∫ s in (0 : ℝ)..t, h s * α s * star (h s)) * h t := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  have hg : Continuous fun s => h s * α s * star (h s) := (hc.mul hα).mul hc.star
  have hd : ∀ t, HasDerivAt
      (fun r => star (h r) * (∫ s in (0 : ℝ)..r, h s * α s * star (h s)) * h r) _ t := fun t =>
    hasDerivAt_star_mul_mul ha hh (integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt)
  refine ⟨by simp, fun t _ => (hd t).continuousAt.continuousWithinAt,
    fun t _ => (hd t).congr_deriv ?_⟩
  simp only [commutatorMap, sub_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  refine congrArg (· - _) ?_
  calc star (h t) * (h t * α t * star (h t)) * h t
      = (star (h t) * h t) * α t * (star (h t) * h t) := by simp only [mul_assoc]
    _ = α t := by rw [(Unitary.mem_iff.1 (hu t)).1, one_mul, mul_one]

end QuasiHamiltonian
