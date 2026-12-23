import Canon.Lemmas.KLR.TailSimple

/-!
# The tail of a module over a Khovanov–Lauda–Rouquier algebra vanishes with `1_{ν',nj}`

The tail `KLRAlgebra.tailObj` of a graded module `L` over `R(ν' + n j)` is the graded
`R(ν')`-module `ι(1 ⊗ ψ(e_{j,n})) L`. It is zero exactly when the idempotent `1_{ν',nj}` kills
`L` (`KLRAlgebra.subsingleton_tailObj_iff`): the idempotent `ι(1 ⊗ ψ(e_{j,n}))` is absorbed by
`1_{ν',nj}`, which in turn lies in the two-sided ideal that it generates.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The tail `ι(1 ⊗ ψ(e_{j,n})) L` of a graded module `L` over `R(ν' + n j)` is zero exactly
when the idempotent `1_{ν',nj}` kills `L`. -/
theorem subsingleton_tailObj_iff (hc : ∀ i j, c i j = c j i) (ν' : Multiset I) (j : I) (n : ℕ)
    (L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I)))) :
    Subsingleton (tailObj Q c hc ν' j n L) ↔
      ∀ x : L, splitIdem Q ν' (n • ({j} : Multiset I)) • x = 0 := by
  have hf : tailHom Q ν' j n 1 * tailHom Q ν' j n 1 = tailHom Q ν' j n 1 := by
    rw [← map_mul, one_mul]
  constructor
  · intro hsub x
    have hall : ∀ y : L, tailHom Q ν' j n 1 • y = 0 := fun y => by
      have hmem : tailHom Q ν' j n 1 • y ∈
          GradedModuleCatB.restrictCarrier (tailHom Q ν' j n) L := by
        show tailHom Q ν' j n 1 • tailHom Q ν' j n 1 • y = tailHom Q ν' j n 1 • y
        rw [← mul_smul, hf]
      exact congrArg Subtype.val (hsub.elim (⟨_, hmem⟩ : tailObj Q c hc ν' j n L) 0)
    obtain ⟨m, u, v, huv⟩ := exists_sum_mul_tailHom_one_mul_eq_splitIdem Q ν' j n
    rw [← huv, Finset.sum_smul]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [mul_smul, mul_smul, hall, smul_zero]
  · intro h
    refine ⟨fun x y => ?_⟩
    have h0 : ∀ z : GradedModuleCatB.restrictCarrier (tailHom Q ν' j n) L, z = 0 := fun z => by
      refine Subtype.ext ?_
      have hz : tailHom Q ν' j n 1 • (z : L) = (z : L) := z.2
      have hsplit : tailHom Q ν' j n 1 =
          tailHom Q ν' j n 1 * splitIdem Q ν' (n • ({j} : Multiset I)) := by
        rw [tailHom_apply, ← juxt_one, ← map_mul, Algebra.TensorProduct.one_def,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
      rw [← hz, hsplit, mul_smul, h, smul_zero]
      rfl
    exact (h0 x).trans (h0 y).symm

end KLRAlgebra
