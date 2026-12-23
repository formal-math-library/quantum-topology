import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterGrading
import Canon.Lemmas.Lie.TwistedRMatrix.FamilyOrder
import Canon.Lemmas.Lie.TwistedRMatrix.PrincipalAutomorphism

/-!
# The Coxeter automorphism of a family of operators

A family of operators on the eigenspaces of an automorphism of finite order has simple weights and a
principal element, hence a Coxeter automorphism. The simple weights of this automorphism are those
of the family.

## Main definitions

* `FurtherNotions.IsCoxeterFrame`: a family with its Coxeter automorphism.

## Main results

* `FurtherNotions.exists_isCoxeterFrame`: existence.
* `FurtherNotions.IsCoxeterFrame.exists_isSimpleWeight`,
  `FurtherNotions.IsCoxeterFrame.exists_simpleWeights`: the two notions of simple weights.
-/

noncomputable section

open Module Module.End Complex LieAlgebra LieAlgebra.BelavinDrinfeld

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {A C : g ≃ₗ⁅ℂ⁆ g} {N M : ℕ}
  {F : ℤ → Module.End ℂ g} {h : LieSubalgebra ℂ g} {f : g × ℤ →+ ℚ} {x t v : g} {m : ℤ}

/-- A family of operators on the eigenspaces of an automorphism `A` with an additive function, a
principal element `x` and the Coxeter automorphism that `A` and `x` give. -/
structure IsCoxeterFrame (A C : g ≃ₗ⁅ℂ⁆ g) (N M : ℕ) (F : ℤ → Module.End ℂ g)
    (h : LieSubalgebra ℂ g) (f : g × ℤ →+ ℚ) (x : g) : Prop where
  order : IsFamilyOrder N (coxeterDegree A N) F h f
  pow_eq_one : (A : g →ₗ[ℂ] g) ^ N = 1
  principal : IsPrincipalElement N M (coxeterDegree A N) h f x
  coxeter : IsCoxeterAutomorphism C M h
  bidegree_le : ∀ n m, bidegree N M (coxeterDegree A N) x n m ≤ coxeterDegree C M m
  apply_eq : ∀ y, ∀ c : ℂ, ⁅x, y⁆ = c • y → C y = exp (c * (2 * Real.pi * I / M)) • A y

variable [FiniteDimensional ℂ g] [IsSimple ℂ g]

/-- Every family of operators on the eigenspaces of an automorphism of finite order has a Coxeter
automorphism. -/
theorem exists_isCoxeterFrame (hA : (A : g →ₗ[ℂ] g) ^ N = 1)
    (hF : IsLoopCayley (killingForm ℂ g) N (coxeterDegree A N) F) :
    ∃ C M h f x, IsCoxeterFrame A C N M F h f x := by
  obtain ⟨h, f, hf⟩ := hF.exists_isFamilyOrder
  obtain ⟨M, x, hx⟩ := hf.order.exists_isPrincipalElement
  obtain ⟨C, hC, hle, hCA⟩ := exists_isCoxeterAutomorphism hx
  exact ⟨C, M, h, f, x, hf, hA, hx, hC, hle, hCA⟩

namespace IsCoxeterFrame

variable (hS : IsCoxeterFrame A C N M F h f x)
include hS

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
/-- A weight vector of the Coxeter automorphism is one of the family. -/
theorem exists_mem_loopWeight (hv : v ∈ loopWeight (coxeterDegree C M) h t m)
    (hv0 : v ≠ 0) : ∃ n : ℤ, killingForm ℂ g t x + n * (M / N : ℂ) = m ∧
      v ∈ loopWeight (coxeterDegree A N) h t n := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.order.cayley.grading.ne_zero
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.coxeter.ne_zero
  rw [mem_loopWeight, mem_coxeterDegree] at hv
  have h1 := hS.apply_eq v _ (hv.2 x hS.principal.mem)
  set c := killingForm ℂ g t x
  have h2 : A v = exp ((m - c) * (2 * Real.pi * I / M)) • v := by
    rw [hv.1, ← exp_int_mul] at h1
    have h3 := congrArg (exp (-(c * (2 * Real.pi * I / M))) • ·) h1
    simp only [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul] at h3
    rw [← h3]
    congr 2
    ring
  have hpow : ∀ k : ℕ, ((A : g →ₗ[ℂ] g) ^ k) v = exp ((m - c) * (2 * Real.pi * I / M)) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      change _ • A v = _
      rw [h2, smul_smul, ← pow_succ]
  have h3 := hpow N
  rw [hS.pow_eq_one, Module.End.one_apply, ← exp_nat_mul] at h3
  have h4 : exp (N * ((m - c) * (2 * Real.pi * I / M))) = 1 :=
    smul_left_injective ℂ hv0 (h3.symm.trans (one_smul ℂ v).symm)
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h4
  have hn' : c + n * (M / N : ℂ) = m := by
    have h5 : (N : ℂ) * (m - c) = n * M := by
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      field_simp at hn
      linear_combination hn
    field_simp
    linear_combination -h5
  refine ⟨n, hn', mem_loopWeight.2 ⟨mem_coxeterDegree.2 ?_, hv.2⟩⟩
  rw [h2, ← exp_int_mul]
  congr 2
  rw [← hn']
  field_simp
  ring

/-- A simple weight of the Coxeter automorphism is one of the family, with the same vectors. -/
theorem exists_isSimpleWeight (γ : simpleWeights hS.coxeter) :
    ∃ q, IsSimpleWeight (coxeterDegree A N) h f q ∧ (∀ k : h, killingForm ℂ g q.1 k = γ.1 k) ∧
      coxeterWeightSpace C M h 1 γ.1 = loopWeight (coxeterDegree A N) h q.1 q.2 := by
  obtain ⟨t, ht, htγ⟩ := hS.order.order.torus.exists_killingForm_eq γ.1
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot γ.2
  rw [coxeterWeightSpace_eq htγ] at hv
  obtain ⟨n, hn, hvn⟩ := hS.exists_mem_loopWeight hv hv0
  refine ⟨(t, n), hS.principal.isSimpleWeight (isLoopWeight_of_mem ht hvn hv0) (by simpa using hn),
    htγ, le_antisymm (fun w hw ↦ ?_) fun w hw ↦ ?_⟩
  · rw [coxeterWeightSpace_eq htγ] at hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact zero_mem _
    obtain ⟨n', hn', hwn⟩ := hS.exists_mem_loopWeight hw hw0
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.order.cayley.grading.ne_zero
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.coxeter.ne_zero
    have h1 : (n' : ℂ) = n := mul_right_cancel₀ (div_ne_zero hM hN) (by linear_combination hn' - hn)
    obtain rfl : n' = n := by exact_mod_cast h1
    exact hwn
  · rw [coxeterWeightSpace_eq htγ]
    exact mem_loopWeight.2 ⟨hS.bidegree_le n 1 (hS.principal.loopWeight_le_bidegree hn hw),
      (mem_loopWeight.1 hw).2⟩

omit [IsSimple ℂ g] in
/-- A simple weight of the family is one of the Coxeter automorphism. -/
theorem exists_simpleWeights {q : g × ℤ} (hq : IsSimpleWeight (coxeterDegree A N) h f q) :
    ∃ γ : simpleWeights hS.coxeter, ∀ k : h, killingForm ℂ g q.1 k = γ.1 k := by
  obtain ⟨v, hv, hv0⟩ := hq.2.1.1.exists_mem
  have ht : ∀ k : h, killingForm ℂ g q.1 k = (killingForm ℂ g q.1).comp (h.incl : h →ₗ[ℂ] g) k :=
    fun k ↦ rfl
  refine ⟨⟨(killingForm ℂ g q.1).comp (h.incl : h →ₗ[ℂ] g), fun h0 ↦ hv0 ?_⟩, ht⟩
  rw [coxeterWeightSpace_eq ht] at h0
  rw [← Submodule.mem_bot ℂ, ← h0]
  exact mem_loopWeight.2 ⟨hS.bidegree_le q.2 1 (hS.principal.loopWeight_le_bidegree
    (by simpa using hS.principal.apply_simple q hq) hv), (mem_loopWeight.1 hv).2⟩

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
/-- A simple weight is determined by its first component. -/
theorem eq_of_fst_eq {p q : g × ℤ} (hp : IsSimpleWeight (coxeterDegree A N) h f p)
    (hq : IsSimpleWeight (coxeterDegree A N) h f q) (hpq : p.1 = q.1) : p = q := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.order.cayley.grading.ne_zero
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.coxeter.ne_zero
  have h1 := hS.principal.apply_simple p hp
  have h2 := hS.principal.apply_simple q hq
  rw [hpq] at h1
  have h3 : (p.2 : ℂ) = q.2 := mul_right_cancel₀ (div_ne_zero hM hN) (by linear_combination h1 - h2)
  exact Prod.ext hpq (by exact_mod_cast h3)

end IsCoxeterFrame

end FurtherNotions
