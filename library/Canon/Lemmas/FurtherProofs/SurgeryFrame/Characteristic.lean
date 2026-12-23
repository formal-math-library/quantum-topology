/-
Characteristic elements of symmetric forms over the field with two elements.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Characteristic sublinks

A framed link has a sublink whose linking numbers with each component have the parity of the framing
of this component.  This is a property of symmetric matrices over the field with two elements.

## Main results

* `FurtherProofs.SurgeryFrame.exists_sum_mul_eq_diag`: the diagonal of such a matrix is in its
  range.
* `FurtherProofs.SurgeryFrame.exists_prod_eq_diag`: the same in terms of signs.
-/

noncomputable section

namespace FurtherProofs.SurgeryFrame

/-- The diagonal of a symmetric matrix over the field with two elements is in its range. -/
theorem exists_sum_mul_eq_diag {n : ℕ} {N : Fin n → Fin n → ZMod 2} (h : ∀ i j, N i j = N j i) :
    ∃ y : Fin n → ZMod 2, ∀ i, ∑ j, N i j * y j = N i i := by
  by_contra hd
  have hd' : (fun i => N i i) ∉ (Matrix.of N).mulVecLin.range := fun ⟨y, hy⟩ => hd ⟨y, congrFun hy⟩
  obtain ⟨f, hfd, hf⟩ := Submodule.exists_le_ker_of_notMem hd'
  have hfx := fun x => f.pi_apply_eq_sum_univ x
  set z : Fin n → ZMod 2 := fun i => f fun j => if i = j then 1 else 0
  have hz : ∀ j, ∑ i, z i * N i j = 0 := fun j => by
    have h1 : f (Matrix.mulVec (.of N) (Pi.single j 1)) = 0 := hf ⟨_, rfl⟩
    rw [Matrix.mulVec_single_one, hfx] at h1
    simpa [mul_comm] using h1
  have hsq : ∀ a b : ZMod 2, b * a * b = a * b := by decide
  have htwo : ∀ a b c : ZMod 2, a * b * c + c * b * a = 0 := by decide
  have hoff : ∑ p : Fin n × Fin n, (if p.1 = p.2 then 0 else z p.1 * N p.1 p.2 * z p.2) = 0 :=
    Finset.sum_involution (fun p _ => p.swap) (fun p _ => by
      by_cases hp : p.1 = p.2
      · simp [hp]
      · rw [if_neg hp, if_neg (show p.swap.1 ≠ p.swap.2 from Ne.symm hp), Prod.fst_swap,
          Prod.snd_swap, h p.2 p.1, htwo])
      (fun p _ hp e => hp (if_pos (congrArg Prod.snd e))) (fun _ _ => Finset.mem_univ _)
      fun _ _ => rfl
  refine hfd ?_
  calc f (fun i => N i i) = ∑ i, ∑ j, (if i = j then z i * N i j * z j else 0) := by
        rw [hfx]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hsq, smul_eq_mul]
    _ = ∑ p : Fin n × Fin n, ((if p.1 = p.2 then z p.1 * N p.1 p.2 * z p.2 else 0) +
          if p.1 = p.2 then 0 else z p.1 * N p.1 p.2 * z p.2) := by
        rw [Finset.sum_add_distrib, hoff, add_zero, Fintype.sum_prod_type]
    _ = ∑ j, ∑ i, z i * N i j * z j := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hz, zero_mul]

/-- **Characteristic sets.**  In a symmetric matrix of signs there are columns whose product is the
diagonal. -/
theorem exists_prod_eq_diag {n : ℕ} {ν : Fin n → Fin n → ℂ} (h : ∀ i j, ν i j = 1 ∨ ν i j = -1)
    (hs : ∀ i j, ν i j = ν j i) : ∃ Y : Finset (Fin n), ∀ i, ∏ j ∈ Y, ν i j = ν i i := by
  classical
  let k : Fin n → Fin n → ℕ := fun i j => if ν i j = 1 then 0 else 1
  have hk : ∀ i j, ν i j = (-1) ^ k i j := fun i j => by
    rcases h i j with e | e
    · simp [k, e]
    · simp [k, e, show (-1 : ℂ) ≠ 1 by norm_num]
  obtain ⟨y, hy⟩ := exists_sum_mul_eq_diag (N := fun i j => (k i j : ZMod 2))
    fun i j => by simp only [k, hs i j]
  have hmul : ∀ a b : ZMod 2, (if b = 1 then a else 0) = a * b := by decide
  refine ⟨Finset.univ.filter (y · = 1), fun i => ?_⟩
  rw [Finset.prod_congr rfl fun j _ => hk i j, Finset.prod_pow_eq_pow_sum, hk i i,
    neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k i i)]
  refine congrArg _ ((ZMod.natCast_eq_natCast_iff' _ _ 2).1 ?_)
  rw [← hy i, Nat.cast_sum, Finset.sum_filter]
  simp only [hmul]

end FurtherProofs.SurgeryFrame
