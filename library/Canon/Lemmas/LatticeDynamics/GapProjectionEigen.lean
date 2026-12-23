/-
Spectral projections of self-adjoint operators in finite dimension.
-/
import Canon.Lemmas.LatticeDynamics.SpectralFlow
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The projection below a gap in finite dimension

In a finite-dimensional C⋆-algebra every spectrum is finite, and for a self-adjoint operator on a
finite-dimensional Hilbert space the functional calculus acts on eigenvectors by the value at the
eigenvalue; hence `gapProjection H μ` is the star projection on the eigenspaces for eigenvalues
at most `μ`.

* `LatticeDynamics.finite_spectrum_real`: finiteness of the spectrum.
* `LatticeDynamics.cfc_apply_eigenvector`: the calculus on an eigenvector.
* `LatticeDynamics.range_gapProjection`: the range of the projection.
-/

open Set

namespace LatticeDynamics

/-- A spectral projection below a level is a star projection. -/
theorem isStarProjection_gapProjection {A : Type*} [CStarAlgebra A] (H : A)
    (hfin : (spectrum ℝ H).Finite) (μ : ℝ) : IsStarProjection (gapProjection H μ) := by
  refine ⟨?_, cfc_predicate _ _⟩
  show gapProjection H μ * gapProjection H μ = gapProjection H μ
  rw [gapProjection, ← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _)]
  exact cfc_congr fun x _ => by by_cases h : x ≤ μ <;> simp [h]

/-- In a finite-dimensional algebra every real spectrum is finite. -/
theorem finite_spectrum_real {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] (a : A) :
    (spectrum ℝ a).Finite := by
  have hne := minpoly.ne_zero (IsIntegral.of_finite ℂ a)
  have hfin : (spectrum ℂ a).Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hne).subset fun z hz => ?_
    have h := spectrum.subset_polynomial_aeval a (minpoly ℂ a) ⟨z, hz, rfl⟩
    rw [minpoly.aeval] at h
    rcases subsingleton_or_nontrivial A with hA | hA
    · simp [spectrum.of_subsingleton] at hz
    · rwa [spectrum.zero_eq, mem_singleton_iff] at h
  rw [← spectrum.preimage_algebraMap (R := ℝ) ℂ]
  exact hfin.preimage Complex.ofReal_injective.injOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] {H : E →L[ℂ] E}

/-- A spectral projection maps into the eigenspace of its point. -/
theorem apply_pointProjection_apply (hH : IsSelfAdjoint H) (y : ℝ) (v : E) :
    H (pointProjection H y v) = (y : ℂ) • pointProjection H y v := by
  simpa using DFunLike.congr_fun (mul_pointProjection hH (finite_spectrum_real H) y) v

/-- The functional calculus acts on an eigenvector by the value at the eigenvalue. -/
theorem cfc_apply_eigenvector (hH : IsSelfAdjoint H) (f : ℝ → ℝ) {x : ℝ} {v : E}
    (hv : H v = (x : ℂ) • v) : cfc f H v = (f x : ℂ) • v := by
  have hzero : ∀ y, y ≠ x → pointProjection H y v = 0 := by
    intro y hy
    have hc : Commute (pointProjection H y) H := (Commute.refl H).cfc_real _
    have h := DFunLike.congr_fun hc.eq v
    simp only [mul_apply_eq_comp, hv, map_smul,
      apply_pointProjection_apply hH] at h
    have h' : ((x : ℂ) - y) • pointProjection H y v = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.1 h').resolve_left
      (sub_ne_zero.2 fun e => hy (Complex.ofReal_injective e).symm)
  have hfin := finite_spectrum_real H
  have hsum : ∀ g : ℝ → ℝ,
      cfc g H v = ∑ y ∈ hfin.toFinset, (g y : ℂ) • pointProjection H y v := fun g => by
    simp [cfc_eq_sum_pointProjection hfin g]
  have hone : v = ∑ y ∈ hfin.toFinset, pointProjection H y v := by
    simpa [cfc_one ℝ H hH] using hsum 1
  rw [hsum f]
  conv_rhs => rw [hone, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y = x
  · rw [h]
  · rw [hzero y h, smul_zero, smul_zero]

/-- The range of the projection below a level is the sum of the eigenspaces of the eigenvalues
at most the level. -/
theorem range_gapProjection (hH : IsSelfAdjoint H) (μ : ℝ) :
    LinearMap.range (gapProjection H μ).toLinearMap =
      ⨆ x ∈ Iic μ, Module.End.eigenspace H.toLinearMap (x : ℂ) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx v hv => ?_)
  · rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, gapProjection,
      cfc_eq_sum_pointProjection (finite_spectrum_real H)]
    simp only [sum_apply, smul_apply]
    refine Submodule.sum_mem _ fun y _ => ?_
    by_cases hy : y ≤ μ
    · refine Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem (mem_Iic.2 hy) ?_)
      rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, indicator_of_mem
        (mem_Iic.2 hy), Pi.one_apply, one_smul]
      exact apply_pointProjection_apply hH y v
    · rw [indicator_of_notMem (fun h => hy (mem_Iic.1 h)), zero_smul]
      exact zero_mem _
  · rw [Module.End.mem_eigenspace_iff] at hv
    refine ⟨v, ?_⟩
    rw [ContinuousLinearMap.coe_coe, gapProjection, cfc_apply_eigenvector hH _ hv,
      indicator_of_mem hx, Pi.one_apply, Complex.ofReal_one, one_smul]

end LatticeDynamics
