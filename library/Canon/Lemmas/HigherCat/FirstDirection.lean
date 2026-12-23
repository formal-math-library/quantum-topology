import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.Contractible

/-!
# The first direction of an (n+1)-uple simplicial space

For a fixed multi-index `k` of the last `n` indices, the levels `X_{m, k}` of an (n+1)-uple
simplicial space `X` form a simplicial space in the first index `m`. This file identifies it
with the slice of `X` in the first direction, so that it is a Segal space when `X` satisfies the
Segal condition in each direction.

## Main results

* `HigherCat.NUpleSimplicialSpace.curry_comp_evaluation`: the identification with a slice.
* `HigherCat.IsNUpleSegal.isSegalSpace_curry_comp_evaluation`: the Segal condition.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- Putting a variable simplex in front of a fixed multi-index `k` is inserting it at place `0`
of the multi-index with any simplex `a` in front of `k`. -/
theorem sectL_comp_consFunctor (k : Fin n → SimplexCategory) (a : SimplexCategory) :
    Prod.sectL SimplexCategory k ⋙ consFunctor n = sliceFunctor 0 ((consAt n a).obj k) := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.cases with
  | zero =>
    show 𝟭 SimplexCategory =
      if (0 : Fin (n + 1)) = 0 then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj a
    rw [if_pos rfl]
  | succ j =>
    show (Functor.const SimplexCategory).obj (k j) =
      if j.succ = 0 then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (k j)
    rw [if_neg (Fin.succ_ne_zero j)]

/-- The simplicial space of the levels `X_{m, k}` of an (n+1)-uple simplicial space, for a
fixed multi-index `k` of the last `n` indices, is the slice of `X` in the first direction. -/
theorem NUpleSimplicialSpace.curry_comp_evaluation (X : NUpleSimplicialSpace.{u} (n + 1))
    (k : Fin n → SimplexCategory) (a : SimplexCategory) :
    X.curry ⋙ (evaluation _ _).obj (op k) = X.slice 0 ((consAt n a).obj k) := by
  show (Prod.sectL SimplexCategory k ⋙ consFunctor n).op ⋙ X = _
  rw [sectL_comp_consFunctor k a]
  rfl

/-- In an (n+1)-uple Segal space the levels `X_{m, k}`, for a fixed multi-index `k` of the last
`n` indices, form a Segal space. -/
theorem IsNUpleSegal.isSegalSpace_curry_comp_evaluation {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsNUpleSegal X) (k : Fin n → SimplexCategory) :
    IsSegalSpace (X.curry ⋙ (evaluation _ _).obj (op k)) := by
  rw [NUpleSimplicialSpace.curry_comp_evaluation X k ⦋0⦌]
  exact h 0 _

end HigherCat
