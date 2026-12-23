/-
Restriction decompositions of shifted modules.
-/
import Canon.GradedModule.Shift
import Canon.KLR.GrothendieckRing

/-!
# Restriction decompositions and shifts

A decomposition of the restriction of a graded `R(ν' + ν'')`-module `X` into outer tensor
products `M a ⊠ N a` gives a decomposition of the restriction of the shifted module `X{a}`
into the outer tensor products `(M a){a} ⊠ N a`, by the same bilinear maps.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

open GradedModuleCatB

variable {I : Type u} {k : Type v} [Field k] {c : I → I → ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous c Q)] {ν' ν'' : Multiset I}

/-- A restriction decomposition of `X` by the families `M` and `N` is a restriction
decomposition of the shift `X{a}` by the shifts `(M i){a}` and the same `N`. -/
theorem IsRestrictionDecomposition.shift {X : GradedModuleCatB (grading c Q (ν' + ν''))}
    {n : ℕ} {M : Fin n → GradedModuleCatB (grading c Q ν')}
    {N : Fin n → GradedModuleCatB (grading c Q ν'')}
    (h : IsRestrictionDecomposition c Q X M N) (a : ℤ) :
    IsRestrictionDecomposition c Q (X.shift a) (fun i => (M i).shift a) N := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  refine ⟨φ, h1, fun b d d' m x hm hx => ?_, h3, h4⟩
  have h5 := h2 b (d - a) d' m x hm hx
  rwa [sub_add_eq_add_sub] at h5

end KLRAlgebra
