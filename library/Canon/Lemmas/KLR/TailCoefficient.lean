import Canon.Lemmas.GradedModule.Linear
import Canon.Lemmas.KLR.TailFunctor
import Canon.Lemmas.KLR.TailReciprocity

/-!
# Morphisms from a module induced along the tail homomorphism

Let `P` be a graded module over the Khovanov–Lauda–Rouquier algebra `R(ν')` and `L` a graded
module over `R(ν' + n j)`. By Frobenius reciprocity the morphisms from the module induced from
`P` along `a ↦ ι(a ⊗ ψ(e_{j,n}))` to a shift of `L` are the morphisms from `P` to the shift of
the tail of `L`. This file computes the dimension of this space in two cases:

* `KLRAlgebra.finrank_induce_tailHom_hom_eq_zero`: it is `0` when no sequence of `L` ends in
  `j^n`, the tail of `L` being zero;
* `KLRAlgebra.finrank_induce_tailHom_hom_of_iso`: when the tail of `L` is the shift by `t` of a
  module `S`, it is the dimension of the space of the morphisms from `P` to the shift of `S` by
  `t + s`.

Both rest on two general facts on the spaces of morphisms of graded modules over a graded
algebra over a field: `GradedModuleCatB.finrank_hom_congr_right` and
`GradedModuleCatB.finrank_hom_eq_zero_of_subsingleton`.
-/

universe u v

open CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Isomorphic targets have spaces of morphisms of the same dimension. -/
theorem finrank_hom_congr_right (M : GradedModuleCatB 𝒜) {N N' : GradedModuleCatB 𝒜}
    (e : N ≅ N') : Module.finrank k (M ⟶ N) = Module.finrank k (M ⟶ N') :=
  (Linear.homCongr k (Iso.refl M) e).finrank_eq

/-- There are no nonzero morphisms to a zero module. -/
theorem finrank_hom_eq_zero_of_subsingleton (M N : GradedModuleCatB 𝒜) [Subsingleton N] :
    Module.finrank k (M ⟶ N) = 0 :=
  have : Subsingleton (M ⟶ N) := ⟨fun _ _ => hom_ext_apply fun _ => Subsingleton.elim _ _⟩
  Module.finrank_zero_of_subsingleton

end GradedModuleCatB

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- If no sequence of `L` ends in `j^n`, there are no nonzero morphisms from a module induced
along `a ↦ ι(a ⊗ ψ(e_{j,n}))` to a shift of `L`. -/
theorem finrank_induce_tailHom_hom_eq_zero (hc : ∀ i j, c i j = c j i) (ν' : Multiset I) (j : I)
    (n : ℕ) (P : GradedModuleCatB (grading c Q ν'))
    (L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I))))
    (h : ∀ x : L, splitIdem Q ν' (n • ({j} : Multiset I)) • x = 0) (s : ℤ) :
    Module.finrank k ((GradedModuleCatB.induce (tailHom Q ν' j n)
        (tailHom_mem_grading Q c hc ν' j n)).obj P ⟶ L.shift s) = 0 := by
  have : Subsingleton ((tailObj Q c hc ν' j n L).shift s) :=
    (subsingleton_tailObj_iff c Q hc ν' j n L).2 h
  rw [finrank_induce_tailHom_hom]
  exact GradedModuleCatB.finrank_hom_eq_zero_of_subsingleton P _

/-- If the tail of `L` is the shift by `t` of `S`, the morphisms from the module induced from `P`
to the shift of `L` by `s` are the morphisms from `P` to the shift of `S` by `t + s`. -/
theorem finrank_induce_tailHom_hom_of_iso (hc : ∀ i j, c i j = c j i) (ν' : Multiset I) (j : I)
    (n : ℕ) (P S : GradedModuleCatB (grading c Q ν'))
    (L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I)))) (t : ℤ)
    (e : tailObj Q c hc ν' j n L ≅ S.shift t) (s : ℤ) :
    Module.finrank k ((GradedModuleCatB.induce (tailHom Q ν' j n)
        (tailHom_mem_grading Q c hc ν' j n)).obj P ⟶ L.shift s) =
      Module.finrank k (P ⟶ S.shift (t + s)) := by
  rw [finrank_induce_tailHom_hom]
  exact (GradedModuleCatB.finrank_hom_congr_right P
    ((GradedModuleCatB.shiftFunctor (grading c Q ν') s).mapIso e)).trans
    (GradedModuleCatB.finrank_hom_congr_right P (GradedModuleCatB.shiftAddIso S t s).symm)

end KLRAlgebra
