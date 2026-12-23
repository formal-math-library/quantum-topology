import Canon.Lemmas.InvariantTheory.PairingInvariants
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The first fundamental theorem for the symplectic group

A tensor fixed by the tensor powers of all symplectic matrices over `ℂ` is a combination of the
pairing tensors of the form `J` (`InvariantTheory.mem_pairSpan_symplectic`). The transvections
give the infinitesimal invariance; for a tensor `T` orthogonal to the pairing tensors the sum of
the squared lengths of the `E_ab T` would then be `-m` times that of `T`.
-/

namespace InvariantTheory

open Matrix
open scoped ComplexOrder

variable {l : Type} [Fintype l] [DecidableEq l]

/-- The nilpotent matrix of a transvection. -/
def transvectionLog (v : l ⊕ l → ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ :=
  vecMulVec v (v ᵥ* Matrix.J l ℂ)

/-- Transvections are symplectic. -/
theorem one_add_smul_transvectionLog_mem (v : l ⊕ l → ℂ) (t : ℂ) :
    1 + t • transvectionLog v ∈ symplecticGroup l ℂ := by
  set w := v ᵥ* Matrix.J l ℂ with hw
  have hJv : Matrix.J l ℂ *ᵥ v = -w := by
    rw [hw, ← vecMul_transpose, Matrix.J_transpose, vecMul_neg]
  have hwv : w ⬝ᵥ v = 0 := by
    have h : w ⬝ᵥ v = -(w ⬝ᵥ v) := by
      calc w ⬝ᵥ v = v ⬝ᵥ (Matrix.J l ℂ *ᵥ v) := (dotProduct_mulVec _ _ _).symm
        _ = -(w ⬝ᵥ v) := by rw [hJv, dotProduct_neg, dotProduct_comm]
    exact self_eq_neg.1 h
  have h1 : (transvectionLog v)ᵀ * Matrix.J l ℂ = vecMulVec w w := by
    rw [transvectionLog, transpose_vecMulVec, vecMulVec_mul]
  have h2 : Matrix.J l ℂ * transvectionLog v = -vecMulVec w w := by
    rw [transvectionLog, mul_vecMulVec, hJv, neg_vecMulVec]
  have h3 : vecMulVec w w * transvectionLog v = 0 := by
    rw [transvectionLog, vecMulVec_mul_vecMulVec, hwv]
    simp
  rw [SymplecticGroup.mem_iff']
  simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, h1, h2, h3, smul_zero, add_zero]
  rw [smul_neg]; abel

/-- An invariant of the symplectic group is annihilated by the transvection logarithms. -/
theorem derivMatrix_transvectionLog_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : (ι → l ⊕ l) → ℂ} (hT : ∀ g ∈ symplecticGroup l ℂ, piPower ι g *ᵥ T = T)
    (v : l ⊕ l → ℂ) : derivMatrix ι (transvectionLog v) *ᵥ T = 0 := by
  funext i
  let M : Matrix (l ⊕ l) (l ⊕ l) (Polynomial ℂ) := of fun a b =>
    Polynomial.C ((1 : Matrix (l ⊕ l) (l ⊕ l) ℂ) a b) +
      Polynomial.X * Polynomial.C (transvectionLog v a b)
  rw [derivMatrix_mulVec_eq_derivative M (by simp [M]) (by simp [M]) T i]
  have h : (piPower ι M *ᵥ fun j => Polynomial.C (T j)) i = Polynomial.C (T i) :=
    Polynomial.funext fun t => by
      conv_rhs => rw [Polynomial.eval_C, ← hT _ (one_add_smul_transvectionLog_mem v t)]
      simp [mulVec, dotProduct, piPower, piProd, M, Polynomial.eval_finsetSum,
        Polynomial.eval_prod, fun a b => mul_comm t (transvectionLog v a b)]
  rw [h]
  simp

/-- The symplectic Lie algebra is spanned by the transvection logarithms: the needed case. -/
theorem derivMatrix_single_mulVec_symplectic {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : (ι → l ⊕ l) → ℂ} (hT : ∀ g ∈ symplecticGroup l ℂ, piPower ι g *ᵥ T = T) (a c : l ⊕ l) :
    derivMatrix ι (single c a (1 : ℂ)) *ᵥ T =
      derivMatrix ι (of fun b f => Matrix.J l ℂ a b * Matrix.J l ℂ c f) *ᵥ T := by
  set u : l ⊕ l → ℂ := Pi.single c 1 with hu
  set w : l ⊕ l → ℂ := -(Pi.single a 1 ᵥ* Matrix.J l ℂ) with hw
  have hdec : single c a (1 : ℂ) - of (fun b f => Matrix.J l ℂ a b * Matrix.J l ℂ c f) =
      transvectionLog (u + w) - transvectionLog u - transvectionLog w := by
    have hwJ : w ᵥ* Matrix.J l ℂ = Pi.single a 1 := by
      rw [hw, neg_vecMul, vecMul_vecMul, Matrix.J_squared, vecMul_neg, vecMul_one, neg_neg]
    simp only [transvectionLog, add_vecMul, add_vecMulVec, vecMulVec_add, hwJ]
    ext b f
    simp [hu, hw, vecMulVec_apply, single, Pi.single_apply, ite_and]
    by_cases hb : c = b <;> by_cases hf : a = f <;> simp [hb, hf, eq_comm]
    ring
  refine sub_eq_zero.1 ?_
  rw [← sub_mulVec, ← derivMatrix_sub, hdec, derivMatrix_sub, derivMatrix_sub, sub_mulVec,
    sub_mulVec]
  simp only [derivMatrix_transvectionLog_mulVec hT, sub_zero]

/-- The first fundamental theorem for the symplectic group: its invariant tensors are combinations
of the pairing tensors of `J`. -/
theorem mem_pairSpan_symplectic {ι : Type} [Fintype ι] [DecidableEq ι] {T : (ι → l ⊕ l) → ℂ}
    (hT : ∀ g ∈ symplecticGroup l ℂ, piPower ι g *ᵥ T = T) :
    T ∈ pairSpan (Matrix.J l ℂ) ι := by
  refine mem_pairSpan (G := symplecticGroup l ℂ) (fun g hg => SymplecticGroup.mem_iff.1 hg)
    (fun g hg => SymplecticGroup.mem_iff'.1 hg) (fun κ _ _ _ S hS horth => ?_) hT
  have h := sum_derivMatrix_dot (ε := -1) (by rw [Matrix.J_squared, neg_smul, one_smul])
    (derivMatrix_single_mulVec_symplectic hS) horth
  have hnn : 0 ≤ (-1 : ℂ) * Fintype.card κ * (star S ⬝ᵥ S) := h ▸
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => dotProduct_star_self_nonneg _
  have h0 : (Fintype.card κ : ℂ) * (star S ⬝ᵥ S) = 0 := le_antisymm
    (by simpa using hnn) (mul_nonneg (Nat.cast_nonneg _) (dotProduct_star_self_nonneg S))
  exact dotProduct_star_self_eq_zero.1
    ((mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 Fintype.card_pos.ne'))

end InvariantTheory
