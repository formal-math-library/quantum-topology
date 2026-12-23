import Canon.Lemmas.LatticeDynamics.OperatorNet
import Canon.Quantum.PartialTrace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Kernels of partial traces of projections

An operator acting on a set of sites annihilates the range of a projection exactly when its matrix
annihilates the partial trace of the projection, so two projections whose partial traces have the
same kernel are annihilated by the same operators on the sites.

* `LatticeDynamics.mul_starProjection_eq_zero_of_ker_eq`: the transfer.
-/

open Quantum
open scoped ComplexOrder

namespace LatticeDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The partial trace of a projection is `B Bᴴ` for a matrix `B` that an operator on the sites
annihilates exactly when it annihilates the range of the projection. -/
theorem exists_factor_partialTraceOut (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)))
    (A : Finset X) :
    ∃ B : Matrix (∀ i : A, L i) ((∀ i : {x // x ∉ A}, L i) × ∀ x, L x) ℂ,
      partialTraceOut A G.starProjection = B * B.conjTranspose ∧
        ∀ M, localOpOn A M * G.starProjection = 0 ↔ M * B = 0 := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ A) L
  set P := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm G.starProjection with hPdef
  have hPP : P * P.conjTranspose = P := by
    rw [hPdef, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul,
      (isStarProjection_starProjection (U := G)).isSelfAdjoint.star_eq,
      (isStarProjection_starProjection (U := G)).isIdempotentElem.eq]
  refine ⟨Matrix.of fun a zw => P (e.symm (a, zw.1)) zw.2, ?_, fun M => ?_⟩
  · ext a b
    simp only [partialTraceOut, Matrix.of_apply, ← hPdef, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    conv_lhs => rw [← hPP]
    simp [Matrix.mul_apply, e]
  have hentry : ∀ a z v, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (localOpOn A M * G.starProjection) (e.symm (a, z)) v =
      (M * Matrix.of fun a zw => P (e.symm (a, zw.1)) zw.2) a (z, v) := fun a z v => by
    have hl : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (localOpOn A M) = Matrix.of fun x y =>
        (Matrix.kroneckerMap (· * ·) M (1 : Matrix (∀ i : {x // x ∉ A}, L i) _ ℂ)) (e x) (e y) := by
      rw [localOpOn_eq_submatrix, StarAlgEquiv.symm_apply_apply]
      rfl
    rw [map_mul, hl, ← hPdef, Matrix.mul_apply, Matrix.mul_apply, ← e.symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.of_apply, e.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext a zv
    rw [← hentry a zv.1 zv.2, h, map_zero]
    rfl
  · apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ∀ x, L x)).symm
    ext y v
    have := hentry (e y).1 (e y).2 v
    simp only [Prod.mk.eta, e.symm_apply_apply] at this
    rw [this, h, map_zero]
    rfl

/-- **Equal kernels of partial traces.** An operator on the sites of `A` that annihilates `G`
annihilates `G'` when the partial traces of their projections over the other sites have the same
kernel. -/
theorem mul_starProjection_eq_zero_of_ker_eq {G G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))}
    {A : Finset X}
    (hker : LinearMap.ker (Matrix.toLin' (partialTraceOut A G.starProjection)) =
      LinearMap.ker (Matrix.toLin' (partialTraceOut A G'.starProjection)))
    {M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ} (h : localOpOn A M * G.starProjection = 0) :
    localOpOn A M * G'.starProjection = 0 := by
  obtain ⟨B, hB, hBM⟩ := exists_factor_partialTraceOut G A
  obtain ⟨B', hB', hBM'⟩ := exists_factor_partialTraceOut G' A
  rw [hB, hB'] at hker
  have h0 : B * B.conjTranspose * M.conjTranspose = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, (hBM M).1 h, Matrix.conjTranspose_zero,
      Matrix.mul_zero]
  have h1 : B' * B'.conjTranspose * M.conjTranspose = 0 := Matrix.ext fun i a => by
    have hmem : (fun j => M.conjTranspose j a) ∈
        LinearMap.ker (Matrix.toLin' (B' * B'.conjTranspose)) := by
      rw [← hker, LinearMap.mem_ker, Matrix.toLin'_apply]
      exact funext fun i' => congrFun (congrFun h0 i') a
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hmem
    exact congrFun hmem i
  refine (hBM' M).2 ((Matrix.mul_self_mul_conjTranspose_eq_zero B' M).1 ?_)
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1

end LatticeDynamics
