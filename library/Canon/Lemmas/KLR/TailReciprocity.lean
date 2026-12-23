import Canon.Lemmas.GradedModule.InduceAdjunction
import Canon.Lemmas.KLR.TailFunctor

/-!
# Frobenius reciprocity for the tail of a module over a Khovanov–Lauda–Rouquier algebra

The module induced from a graded `R(ν')`-module `P` along `a ↦ ι(a ⊗ ψ(e_{j,n}))` maps to a
graded `R(ν' + n j)`-module `L` as `P` maps to the tail of `L`.

* `KLRAlgebra.tailHom_smul`: the homomorphism `a ↦ ι(a ⊗ ψ(e_{j,n}))` commutes with the scalars.
* `KLRAlgebra.finrank_induce_tailHom_hom`: the morphisms from the induced module to a shift of
  `L` and the morphisms from `P` to the shift of the tail of `L` have the same dimension.
-/

universe u v

open scoped TensorProduct
open CategoryTheory

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

omit [Fact (IsHomogeneous c Q)] in
/-- The homomorphism `a ↦ ι(a ⊗ ψ(e_{j,n}))` commutes with the scalars. -/
theorem tailHom_smul (ν' : Multiset I) (j : I) (n : ℕ) (r : k) (a : KLRAlgebra Q ν') :
    tailHom Q ν' j n (r • a) = r • tailHom Q ν' j n a := by
  rw [tailHom_apply, tailHom_apply, ← TensorProduct.smul_tmul', map_smul]

/-- **Frobenius reciprocity for the tail.** The morphisms from the module induced from `P` along
`a ↦ ι(a ⊗ ψ(e_{j,n}))` to a shift of `L` are the morphisms from `P` to the shift of the tail
of `L`. -/
theorem finrank_induce_tailHom_hom (hc : ∀ i j, c i j = c j i) (ν' : Multiset I) (j : I) (n : ℕ)
    (P : GradedModuleCatB (grading c Q ν'))
    (L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I)))) (s : ℤ) :
    Module.finrank k ((GradedModuleCatB.induce (tailHom Q ν' j n)
        (tailHom_mem_grading Q c hc ν' j n)).obj P ⟶ L.shift s) =
      Module.finrank k (P ⟶ (tailObj Q c hc ν' j n L).shift s) :=
  GradedModuleCatB.finrank_induce_hom (tailHom Q ν' j n) (tailHom_mem_grading Q c hc ν' j n)
    (tailHom_smul Q ν' j n) P (L.shift s)

end KLRAlgebra
