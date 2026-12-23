import Canon.KLR.GrothendieckGroup
import Canon.KLR.ParabolicInduction
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KTheory.OuterInduction

/-!
# The product of classes is the class of the induced module

The product `KLRAlgebra.K0.ind` of the Grothendieck groups of the Khovanov–Lauda–Rouquier
algebras is defined on the classes of homogeneous idempotent matrices. This file shows that it
is the product induced by the induction functor: for finitely generated graded projective
modules `M` over `R(ν)` and `N` over `R(ν')`,
`[M] [N] = [Ind_{ν,ν'} (M ⊠ N)]`, the class of the module
`R(ν + ν') 1_{ν,ν'} ⊗_{R(ν) ⊗ R(ν')} (M ⊗ N)` induced from the outer tensor product along the
parabolic inclusion (`KLRAlgebra.K0.ind_of_of`).
-/

universe u v

open GradedModuleCatB

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] {ν ν' : Multiset I}

/-- The module `Ind_{ν,ν'} (M ⊠ N)` induced from the outer tensor product of finitely generated
graded projective modules `M` over `R(ν)` and `N` over `R(ν')` is finitely generated
projective. -/
theorem isFGProjective_parabolicInd_outer {M : GradedModuleCatB (grading c Q ν)}
    {N : GradedModuleCatB (grading c Q ν')} (hM : isFGProjective (grading c Q ν) M)
    (hN : isFGProjective (grading c Q ν') N) :
    isFGProjective (grading c Q (ν + ν')) ((parabolicInd c Q ν ν').obj (outer M N)) :=
  KTheory.GradedK0.isFGProjective_induce_outer _ _ hM hN

/-- **The product `[Ind]` on classes of modules.** For finitely generated graded projective
modules `M` over `R(ν)` and `N` over `R(ν')`, the product `K0.ind` of their classes is the class
of the induced module `Ind_{ν,ν'} (M ⊠ N) = R(ν + ν') 1_{ν,ν'} ⊗_{R(ν) ⊗ R(ν')} (M ⊗ N)`, where
the outer tensor product `M ⊠ N` is `M ⊗ N` over the ground ring with the total grading. -/
theorem K0.ind_of_of (M : GradedModuleCatB (grading c Q ν))
    (hM : isFGProjective (grading c Q ν) M) (N : GradedModuleCatB (grading c Q ν'))
    (hN : isFGProjective (grading c Q ν') N) :
    K0.ind c Q ν ν' (KTheory.GradedK0.of M hM) (KTheory.GradedK0.of N hN) =
      KTheory.GradedK0.of ((parabolicInd c Q ν ν').obj (outer M N))
        (isFGProjective_parabolicInd_outer c Q hM hN) := by
  rw [K0.ind_eq_extProd]
  exact KTheory.GradedK0.extProd_of_of _ _ _ _ _ (fun _ _ => rfl) M hM N hN

end KLRAlgebra
