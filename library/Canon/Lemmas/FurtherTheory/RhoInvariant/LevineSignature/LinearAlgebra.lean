/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Two bounds for dimensions

Two subspaces of `ℂⁿ` that are orthogonal for a nondegenerate sesquilinear form have dimensions of
sum at most `n`.  If a linear map `ρ` sees only `n` coordinates of its argument and the coefficients
`c` for which `Φ c` has no coordinates, or is killed by `ρ`, have dimensions of sum at most `n`,
then the rank of `ρ` is at most twice the rank of `ρ ∘ Φ`.

## Main results

* `FurtherTheory.Rho.finrank_add_finrank_le_of_orthogonal`: orthogonal subspaces.
* `FurtherTheory.Rho.finrank_range_le_two_mul`: the bound of a rank.
-/

open Module

namespace FurtherTheory.Rho

/-- Subspaces of `ℂⁿ` orthogonal for a nondegenerate sesquilinear form have dimensions of sum at
most `n`. -/
theorem finrank_add_finrank_le_of_orthogonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.det ≠ 0) {N N' : Submodule ℂ (Fin n → ℂ)}
    (h : ∀ c ∈ N, ∀ d ∈ N', star d ⬝ᵥ M.mulVec c = 0) : finrank ℂ N + finrank ℂ N' ≤ n := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  have hinj : Function.Injective (e.toLinearMap ∘ₗ M.mulVecLin) :=
    e.injective.comp (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 hM.isUnit))
  have hle : N'.map e.toLinearMap ≤ (N.map (e.toLinearMap ∘ₗ M.mulVecLin))ᗮ := by
    rintro _ ⟨d, hd, rfl⟩
    refine (Submodule.mem_orthogonal' _ _).2 ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact (dotProduct_comm _ _).trans (h c hc d hd)
  have h1 := Submodule.finrank_add_finrank_orthogonal (N.map (e.toLinearMap ∘ₗ M.mulVecLin))
  have h2 := Submodule.finrank_mono hle
  rw [LinearEquiv.finrank_map_eq] at h2
  rw [← (Submodule.equivMapOfInjective _ hinj N).finrank_eq, finrank_euclideanSpace_fin] at h1
  omega

/-- If `ρ` sees only `n` coordinates of its argument, and the coefficients `c` for which `Φ c` has
no coordinates, or is killed by `ρ`, have dimensions of sum at most `n`, then the rank of `ρ` is
at most twice that of `ρ ∘ Φ`. -/
theorem finrank_range_le_two_mul {F Z Y : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    [AddCommGroup Y] [Module F Y] {n : ℕ} {ρ : Z →ₗ[F] Y} {q : Z →ₗ[F] Fin n → F}
    (hq : LinearMap.ker q ≤ LinearMap.ker ρ) (Φ : (Fin n → F) →ₗ[F] Z)
    (h : finrank F (LinearMap.ker (q ∘ₗ Φ)) + finrank F (LinearMap.ker (ρ ∘ₗ Φ)) ≤ n) :
    FiniteDimensional F (LinearMap.range ρ) ∧
      finrank F (LinearMap.range ρ) ≤ 2 * finrank F (LinearMap.range (ρ ∘ₗ Φ)) := by
  -- `ρ` factors through the coordinates
  let r : LinearMap.range q →ₗ[F] Y :=
    (LinearMap.ker q).liftQ ρ hq ∘ₗ q.quotKerEquivRange.symm.toLinearMap
  have hr : ∀ z, r (q.rangeRestrict z) = ρ z := fun z => by
    show (LinearMap.ker q).liftQ ρ hq (q.quotKerEquivRange.symm ⟨q z, _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hrange : LinearMap.range ρ = LinearMap.range r := by
    rw [← LinearMap.range_comp_of_range_eq_top r q.range_rangeRestrict]
    exact congrArg LinearMap.range (LinearMap.ext fun z => (hr z).symm)
  rw [hrange]
  refine ⟨inferInstance, ?_⟩
  -- the coordinates of the combinations killed by `ρ`
  let g : LinearMap.ker (ρ ∘ₗ Φ) →ₗ[F] LinearMap.ker r :=
    ((q.rangeRestrict ∘ₗ Φ).comp (Submodule.subtype _)).codRestrict _ fun c =>
      (hr _).trans c.2
  have hker : finrank F (LinearMap.ker g) = finrank F (LinearMap.ker (q ∘ₗ Φ)) := by
    have hle : LinearMap.ker (q ∘ₗ Φ) ≤ LinearMap.ker (ρ ∘ₗ Φ) := fun c hc => hq hc
    have : LinearMap.ker g = (LinearMap.ker (q ∘ₗ Φ)).submoduleOf (LinearMap.ker (ρ ∘ₗ Φ)) := by
      ext c
      simp [g, Submodule.submoduleOf]
    rw [this]
    exact (Submodule.submoduleOfEquivOfLe hle).finrank_eq
  have h1 := LinearMap.finrank_range_add_finrank_ker (V := LinearMap.ker (ρ ∘ₗ Φ))
    (V₂ := LinearMap.ker r) g
  have h2 := (LinearMap.range g).finrank_le
  have h3 := r.finrank_range_add_finrank_ker
  have h4 := (LinearMap.range q).finrank_le
  have h5 := (ρ ∘ₗ Φ).finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at h4 h5
  omega

end FurtherTheory.Rho
