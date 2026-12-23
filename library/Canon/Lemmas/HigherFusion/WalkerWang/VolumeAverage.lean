/-
States that are maximally mixed on one finite volume.
-/
import Canon.Lemmas.Quantum.Lattice.LimitStateExistence
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra

/-!
# States that are maximally mixed on one finite volume

Averaging a state over the single-entry operators of a finite volume gives a state whose values
on that volume are normalised traces, so it vanishes on no projection there but zero.

## Main results

* `HigherFusion.WalkerWang.exists_isState_maximallyMixed`: such a state exists.
* `HigherFusion.WalkerWang.exists_projection_mul_eq_zero`: below an operator that is not
  invertible there is room for a nonzero projection.
-/

open Quantum.Lattice
open scoped ComplexOrder InnerProductSpace

namespace HigherFusion.WalkerWang

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)

/-- Averaged over the single-entry operators an operator becomes its trace. -/
theorem sum_matrixUnit_mul_mul_swap {X : Finset V} (a : VolumeOp d X) :
    ∑ u, ∑ v, matrixUnit X u v * a * matrixUnit X v u = (∑ v, opMatrix a v v) • 1 := by
  exact Finset.sum_comm.trans
    ((Finset.sum_congr rfl fun v _ => sum_matrixUnit_mul_mul a v v).trans Finset.sum_smul.symm)

/-- A state that is maximally mixed on the volume `Λ`. -/
theorem exists_isState_maximallyMixed (Λ : Finset V) [Nonempty (∀ x : Λ, Fin (d x))]
    {φ : A →ₗ[ℂ] ℂ} (hφ : CStarAlgebra.IsState φ) :
    ∃ ψ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ψ ∧ ∀ a : VolumeOp d Λ,
      ψ (ι Λ a) = (∑ u, opMatrix a u u) / ((Fintype.card (∀ x : Λ, Fin (d x)) : ℕ) : ℂ) := by
  set n : ℂ := ((Fintype.card (∀ x : Λ, Fin (d x)) : ℕ) : ℂ) with hn
  have hn0 : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let F : A →ₗ[ℂ] A := ∑ u, ∑ v, (LinearMap.mulLeft ℂ (ι Λ (matrixUnit Λ u v))).comp
    (LinearMap.mulRight ℂ (ι Λ (matrixUnit Λ v u)))
  have hF : ∀ x, F x = ∑ u, ∑ v, ι Λ (matrixUnit Λ u v) * (x * ι Λ (matrixUnit Λ v u)) := by
    intro x
    simp [F]
  refine ⟨n⁻¹ • φ.comp F, ⟨fun a => ?_, ?_⟩, fun a => ?_⟩
  · have hpos : ∀ u v, 0 ≤ φ (ι Λ (matrixUnit Λ u v) * (star a * a * ι Λ (matrixUnit Λ v u))) :=
      fun u v => by
        have h := hφ.apply_star_mul_self_nonneg (a * ι Λ (matrixUnit Λ v u))
        rwa [star_mul, ← map_star, star_matrixUnit, mul_assoc, ← mul_assoc (star a)] at h
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hF, map_sum, smul_eq_mul]
    refine mul_nonneg ?_ (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hpos u v)
    rw [hn]
    exact inv_nonneg.2 (Nat.cast_nonneg _)
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, hF, one_mul, ← map_mul, ← map_sum]
    have h := sum_matrixUnit_mul_mul_swap (1 : VolumeOp d Λ)
    simp only [mul_one] at h
    rw [h, map_smul, map_one, map_smul, hφ.apply_one, smul_eq_mul, smul_eq_mul, mul_one,
      show ∑ v, opMatrix (1 : VolumeOp d Λ) v v = n by simp [opMatrix, hn]]
    exact inv_mul_cancel₀ hn0
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, hF, ← mul_assoc, ← map_mul, ← map_sum]
    rw [sum_matrixUnit_mul_mul_swap, map_smul, map_one, map_smul, hφ.apply_one, smul_eq_mul,
      smul_eq_mul, mul_one, div_eq_inv_mul]

variable {n : Type*} [Fintype n]

/-- Below an operator that is not injective there is room: a nonzero projection that it does not
reach. -/
theorem exists_projection_mul_eq_zero [DecidableEq n]
    {a : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {v : EuclideanSpace ℂ n} (hv : v ≠ 0)
    (hav : a v = 0) :
    ∃ x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n, IsStarProjection x ∧ x ≠ 0 ∧ x * a = 0 := by
  set K := LinearMap.range a.toLinearMap
  have hK : K ≠ ⊤ := fun h => by
    have hinj := (LinearMap.injective_iff_surjective (f := a.toLinearMap)).2
      (LinearMap.range_eq_top.1 h)
    exact hv (hinj ((show a.toLinearMap v = 0 from hav).trans (map_zero _).symm))
  refine ⟨Kᗮ.starProjection, isStarProjection_starProjection, fun h => hK ?_, ?_⟩
  · refine Submodule.orthogonal_eq_bot_iff.1 (Submodule.eq_bot_iff _ |>.2 fun w hw => ?_)
    rw [← (Submodule.starProjection_eq_self_iff.2 hw : Kᗮ.starProjection w = w), h]
    rfl
  · ext1 w
    exact (Submodule.starProjection_apply_eq_zero_iff Kᗮ).2
      (Submodule.le_orthogonal_orthogonal K (LinearMap.mem_range_self a.toLinearMap w))

/-- The trace of a nonzero projection is not zero. -/
theorem sum_opMatrix_ne_zero {X : Finset V} {p : VolumeOp d X} (hp : IsStarProjection p)
    (hne : p ≠ 0) : ∑ u, opMatrix p u u ≠ 0 := by
  intro h
  have hM : opMatrix p = (opMatrix p).conjTranspose * opMatrix p := by
    conv_lhs => rw [← hp.isIdempotentElem.eq]
    nth_rw 1 [← hp.isSelfAdjoint.star_eq]
    exact (map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm _ _).trans
      (congrArg (· * opMatrix p) ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm.map_star' _))
  have : opMatrix p = 0 := by
    refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
    rw [← hM]
    exact h
  exact hne (opMatrix_injective (this.trans (map_zero _).symm))

end HigherFusion.WalkerWang
