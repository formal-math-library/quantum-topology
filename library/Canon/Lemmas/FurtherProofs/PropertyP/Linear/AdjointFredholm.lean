/-
The Fredholm property of the adjoint of a Fredholm operator.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointPair
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The adjoint of a Fredholm operator

One operator of an adjoint pair of unbounded operators between Hilbert spaces is Fredholm if the
other is.

## Main results

* `FurtherProofs.PropertyP.IsAdjointPair.range_eq_orthogonal`: the range of the adjoint.
* `FurtherProofs.PropertyP.IsAdjointPair.isFredholm_adjoint`: the Fredholm property and the index.
-/

open scoped RealInnerProductSpace
open Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP.IsAdjointPair

variable {X Y P Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  {j : X →L[ℝ] P} {D : X →L[ℝ] Q} {j' : Y →L[ℝ] Q} {D' : Y →L[ℝ] P}
  (h : IsAdjointPair j D j' D')
include h

/-- The orthogonal complement of the range is the image of the kernel of the adjoint. -/
theorem orthogonal_range : (D.range : Submodule ℝ Q)ᗮ = D'.ker.map (j' : Y →ₗ[ℝ] Q) := by
  ext w
  rw [Submodule.mem_orthogonal, Submodule.mem_map]
  constructor
  · intro hw
    obtain ⟨y, hy, hy'⟩ := h.exists_eq w 0 fun x => by
      rw [inner_zero_left, real_inner_comm]
      exact hw _ ⟨x, rfl⟩
    exact ⟨y, hy', hy⟩
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, rfl⟩
    refine (h.inner_eq x y).trans ?_
    rw [show D' y = 0 from hy, inner_zero_right]

variable [CompleteSpace P] [CompleteSpace Q] (hD : IsFredholm D)
include hD

/-- The range of the adjoint of a Fredholm operator is the orthogonal complement of the kernel. -/
theorem range_eq_orthogonal : (D'.range : Submodule ℝ P) = (D.ker.map (j : X →ₗ[ℝ] P))ᗮ := by
  obtain ⟨R⟩ := hD.nonempty_fredholmPackage
  have h0 (x : X) : D (x - R.quasiInverse (D x)) = 0 := by
    have h1 (z : X) : D z = R.equiv (R.decDom.proj z) := DFunLike.congr_fun R.eq_equiv z
    rw [map_sub, sub_eq_zero, h1 (R.quasiInverse _), h1]
    simp [ContinuousLinearMap.FredholmPackage.quasiInverse, Submodule.projectionOnto_projection]
  ext p
  rw [Submodule.mem_orthogonal]
  constructor
  · rintro ⟨y, rfl⟩ _ ⟨x, hx, rfl⟩
    refine (h.inner_eq x y).symm.trans ?_
    rw [show D x = 0 from hx, inner_zero_left]
  · intro hp
    obtain ⟨y, -, hy⟩ := h.exists_eq ((j ∘L R.quasiInverse).adjoint p) p fun x => by
      have h1 := hp _ ⟨_, h0 x, rfl⟩
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [map_sub, inner_sub_left] at h1
      rw [real_inner_comm, real_inner_comm (j x)]
      exact (sub_eq_zero.1 h1).symm
    exact ⟨y, hy⟩

/-- **The adjoint of a Fredholm operator** is Fredholm, and the index is the difference of the
dimensions of the two kernels. -/
theorem isFredholm_adjoint [CompleteSpace X] [CompleteSpace Y] : IsFredholm D' ∧
    D.toLinearMap.index = (finrank ℝ D.ker : ℤ) - finrank ℝ D'.ker := by
  have := hD.finite_ker
  have := hD.isClosed_range.completeSpace_coe
  have h1 : FiniteDimensional ℝ (Q ⧸ (D.range : Submodule ℝ Q)) := hD.finite_coker
  have h2 : FiniteDimensional ℝ D'.ker := by
    have h3 := (Submodule.quotientEquivOfIsCompl _ _
      (Submodule.isCompl_orthogonal (D.range : Submodule ℝ Q))).finiteDimensional
    rw [h.orthogonal_range] at h3
    exact (D'.ker.equivMapOfInjective (j' : Y →ₗ[ℝ] Q) h.injective').symm.finiteDimensional
  refine ⟨FloerAnalysis.isFredholm_of_semiFredholm h2 ?_ ?_,
    (LongNeck.isFredholm_of_orthogonal_range D D' j' h.injective' hD.finite_ker hD.isClosed_range
      h2 h.orthogonal_range).2⟩
  · rw [h.range_eq_orthogonal hD]
    exact Submodule.isClosed_orthogonal _
  · rw [h.range_eq_orthogonal hD]
    exact (Submodule.quotientEquivOfIsCompl _ _
      (Submodule.isCompl_orthogonal (D.ker.map (j : X →ₗ[ℝ] P))).symm).symm.finiteDimensional

end FurtherProofs.PropertyP.IsAdjointPair
