/-
The bicommutant of a self-adjoint algebra of complex matrices.
-/
import Canon.Lemmas.InvariantTheory.PairingInvariants
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The bicommutant of a self-adjoint algebra of complex matrices

A subalgebra of the complex matrices of a finite size that is closed under the conjugate transpose
is its own bicommutant: the orthogonal projection of the space of matrices onto it commutes with
left multiplication by its elements, so it is given by matrices of the commutant.
-/

namespace InvariantTheory

open Matrix
open scoped ComplexOrder

/-- A self-adjoint algebra of matrices contains every matrix that commutes with its commutant. -/
theorem mem_of_commute_commutant {m : Type} [Fintype m] [DecidableEq m]
    (A : Subalgebra ℂ (Matrix m m ℂ)) (hA : ∀ a ∈ A, aᴴ ∈ A) {X : Matrix m m ℂ}
    (hX : ∀ Y : Matrix m m ℂ, (∀ a ∈ A, a * Y = Y * a) → X * Y = Y * X) : X ∈ A := by
  let vec : Matrix m m ℂ →ₗ[ℂ] (m × m → ℂ) :=
    { toFun := fun M p => M p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S : Submodule ℂ (m × m → ℂ) := (Subalgebra.toSubmodule A).map vec
  have hdot : ∀ M N : Matrix m m ℂ, star (vec M) ⬝ᵥ vec N = (Mᴴ * N).trace := fun M N => by
    simp only [vec, LinearMap.coe_mk, dotProduct, Pi.star_apply,
      Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_comm
  have split : ∀ M : Matrix m m ℂ, ∃ p ∈ A, ∀ a ∈ A, ((M - p)ᴴ * a).trace = 0 := fun M => by
    obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := exists_mem_sub_orthogonal S (vec M)
    exact ⟨p, hp, fun a ha => by rw [← hdot, map_sub]; exact h _ ⟨a, ha, rfl⟩⟩
  choose P hP hP' using split
  have uniq : ∀ M p, p ∈ A → (∀ a ∈ A, ((M - p)ᴴ * a).trace = 0) → P M = p := fun M p hp h => by
    have hmem : P M - p ∈ A := sub_mem (hP M) hp
    have e : ((P M - p)ᴴ * (P M - p)).trace = 0 := by
      have h1 := h _ hmem
      have h2 := hP' M _ hmem
      rw [show (P M - p)ᴴ = (M - p)ᴴ - (M - P M)ᴴ by simp [conjTranspose_sub],
        sub_mul, trace_sub, h1, h2, sub_zero]
    rw [← hdot, dotProduct_star_self_eq_zero] at e
    exact sub_eq_zero.1 (Matrix.ext fun i j => congrFun e (i, j))
  have Padd : ∀ M N, P (M + N) = P M + P N := fun M N => by
    refine uniq _ _ (add_mem (hP M) (hP N)) fun a ha => ?_
    rw [add_sub_add_comm, conjTranspose_add, add_mul, trace_add, hP' M a ha, hP' N a ha, add_zero]
  have Psmul : ∀ (c : ℂ) M, P (c • M) = c • P M := fun c M => by
    refine uniq _ _ (Subalgebra.smul_mem _ (hP M) c) fun a ha => ?_
    rw [← smul_sub, conjTranspose_smul, smul_mul_assoc, trace_smul, hP' M a ha, smul_zero]
  have Pmul : ∀ b ∈ A, ∀ M, P (b * M) = b * P M := fun b hb M => by
    refine uniq _ _ (mul_mem hb (hP M)) fun a ha => ?_
    rw [← mul_sub, conjTranspose_mul, Matrix.mul_assoc]
    exact hP' M _ (mul_mem (hA b hb) ha)
  let Q : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := P, map_add' := Padd, map_smul' := Psmul }
  -- the block of `P` from the column `l` to the column `j`
  let col : m → (m → ℂ) →ₗ[ℂ] Matrix m m ℂ := fun l =>
    { toFun := fun v => Matrix.vecMulVec v (Pi.single l 1)
      map_add' := fun v w => Matrix.add_vecMulVec v w _
      map_smul' := fun c v => Matrix.smul_vecMulVec c v _ }
  let block : m → m → Matrix m m ℂ := fun j l =>
    Matrix.of fun r s => Q (col l (Pi.single s 1)) r j
  have hblock : ∀ j l v r, (block j l *ᵥ v) r = Q (col l v) r j := fun j l v r => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum, map_sum, Matrix.sum_apply]
    simp only [block, mulVec, dotProduct, of_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hcol : ∀ (b : Matrix m m ℂ) l v, col l (b *ᵥ v) = b * col l v := fun b l v => by
    simp [col, Matrix.mul_vecMulVec]
  have hcomm : ∀ j l, ∀ b ∈ A, b * block j l = block j l * b := fun j l b hb => by
    refine Matrix.ext_of_mulVec_single fun s => funext fun r => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hblock, hcol]
    show _ = P (b * _) r j
    rw [Pmul b hb]
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => congrArg _ (hblock j l _ t)
  have hdecomp : ∀ M : Matrix m m ℂ, M = ∑ l, col l (fun r => M r l) := fun M => by
    ext r s
    simp [col, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
  have hQX : P X = X * P 1 := by
    ext r j
    have e : ∀ M : Matrix m m ℂ, ∀ r, P M r j = ∑ l, (block j l *ᵥ fun t => M t l) r :=
      fun M r => by
      simp only [hblock, ← Matrix.sum_apply, ← map_sum, ← hdecomp]
      rfl
    rw [e, Matrix.mul_apply]
    have h1 : (fun t => P 1 t j) = ∑ l, block j l *ᵥ fun t => (1 : Matrix m m ℂ) t l :=
      funext fun t => by rw [e, Finset.sum_apply]
    calc ∑ l, (block j l *ᵥ fun t => X t l) r
        = ∑ l, (X *ᵥ (block j l *ᵥ fun t => (1 : Matrix m m ℂ) t l)) r := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [mulVec_mulVec, hX _ (hcomm j l), ← mulVec_mulVec]
          congr 2
          funext t
          simp [mulVec, dotProduct, one_apply]
      _ = (X *ᵥ fun t => P 1 t j) r := by rw [h1, mulVec_sum, Finset.sum_apply]
      _ = _ := rfl
  have h1 : P 1 = 1 := uniq 1 1 (one_mem A) fun a _ => by simp
  rw [h1, Matrix.mul_one] at hQX
  exact hQX ▸ hP X

end InvariantTheory
