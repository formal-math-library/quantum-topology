import Canon.KLR.NilIdempotent
import Canon.KLR.Grading
import Canon.KLR.Flip
import Canon.KLR.Juxtaposition
import Canon.GradedModule.Restriction
import Canon.Lemmas.KLR.NilIdempotent
import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.GradedModule.Simple

/-!
# The last strands of a module over a Khovanov–Lauda–Rouquier algebra

For a graded module `L` over `R(ν' + n j)`, the last `n` strands of colour `j` are cut off by
the idempotent `ι(1 ⊗ ψ(e_{j,n}))`, where `e_{j,n}` is the idempotent of the nilHecke ring
`R(n j)`: the result is a graded module over `R(ν')`.

## Main definitions

* `KLRAlgebra.tailIdem Q ν j n`: the sum of the idempotents `1_i` over the sequences `i` of
  content `ν` whose last `n` entries are `j`.
* `KLRAlgebra.tailHom Q ν' j n`: the non-unital homomorphism `a ↦ ι(a ⊗ ψ(e_{j,n}))` from
  `R(ν')` to `R(ν' + n j)`.
* `KLRAlgebra.tailObj Q c hc ν' j n L`: the graded `R(ν')`-module `ι(1 ⊗ ψ(e_{j,n})) L`.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

open Classical in
/-- The sum of the idempotents `1_i` of `R(ν)` over the sequences `i` whose last `n` entries
are `j`; it is `0` when `ν` has fewer than `n` strands. -/
noncomputable def tailIdem (ν : Multiset I) (j : I) (n : ℕ) : KLRAlgebra Q ν :=
  ∑ i ∈ (Finset.univ : Finset (Seq ν)).filter fun i =>
    n ≤ Multiset.card ν ∧ ∀ a : Fin (Multiset.card ν), Multiset.card ν ≤ a.1 + n → i a = j,
    idem Q i

/-- The non-unital homomorphism `a ↦ ι_{ν',nj}(a ⊗ ψ(e_{j,n}))` from `R(ν')` to `R(ν' + n j)`:
a diagram of `R(ν')` with the idempotent `ψ(e_{j,n})` of the nilHecke ring placed on its
right. -/
noncomputable def tailHom (ν' : Multiset I) (j : I) (n : ℕ) :
    KLRAlgebra Q ν' →ₙ+* KLRAlgebra Q (ν' + n • ({j} : Multiset I)) where
  toFun a := juxt Q ν' (n • ({j} : Multiset I)) (a ⊗ₜ[k] psi Q _ (nilIdem Q j n))
  map_mul' a b := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← psi_mul, nilIdem_mul_self]
  map_zero' := by rw [TensorProduct.zero_tmul, map_zero]
  map_add' a b := by rw [TensorProduct.add_tmul, map_add]

theorem tailHom_apply (ν' : Multiset I) (j : I) (n : ℕ) (a : KLRAlgebra Q ν') :
    tailHom Q ν' j n a = juxt Q ν' (n • ({j} : Multiset I)) (a ⊗ₜ[k] psi Q _ (nilIdem Q j n)) :=
  rfl

variable (c : I → I → ℤ)

/-- The homomorphism `a ↦ ι(a ⊗ ψ(e_{j,n}))` preserves degrees, for a symmetric form. -/
theorem tailHom_mem_grading (hc : ∀ i j, c i j = c j i) (ν' : Multiset I) (j : I) (n : ℕ) (d : ℤ)
    (a : KLRAlgebra Q ν') (ha : a ∈ grading c Q ν' d) :
    tailHom Q ν' j n a ∈ grading c Q (ν' + n • ({j} : Multiset I)) d := by
  have h := juxt_mem_grading Q c ha (psi_mem_grading Q c hc (nilIdem_mem_grading Q c j n))
  rwa [add_zero] at h

variable [Fact (IsHomogeneous c Q)]

/-- The graded `R(ν')`-module `ι(1 ⊗ ψ(e_{j,n})) L` of a graded module `L` over `R(ν' + n j)`:
the elements `x` of `L` fixed by the idempotent `ι(1 ⊗ ψ(e_{j,n}))`, on which `a` acts as
`ι(a ⊗ ψ(e_{j,n}))`, with the degrees of `L`. -/
noncomputable def tailObj (hc : ∀ i j, c i j = c j i) (ν' : Multiset I) (j : I) (n : ℕ)
    (L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I)))) :
    GradedModuleCatB (grading c Q ν') :=
  GradedModuleCatB.restrictObj (tailHom Q ν' j n) (tailHom_mem_grading Q c hc ν' j n) L

end KLRAlgebra
