import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete

/-!
# Multisimplicial sets as n-uple simplicial spaces with discrete levels

A functor `V` from the opposite of the n-fold power of the simplex category to types gives the
n-uple simplicial space `V ⋙ discrete`, whose levels are the sets `V k` viewed as discrete
simplicial sets. For such a space the Segal, globularity and completeness conditions are
conditions on the simplicial sets obtained from `V` by letting one index vary:

* it is an n-uple Segal space exactly when each of these simplicial sets is strict Segal;
* it is an n-fold Segal space exactly when moreover the degeneracy maps behind an index `0` are
  bijective;
* it satisfies the completeness condition in a direction exactly when the corresponding
  simplicial sets, viewed as simplicial spaces with discrete levels, are complete Segal spaces.

For `n = 2` this gives a criterion for the underlying 2-fold Segal space of `V ⋙ discrete` to be
a complete 2-fold Segal space.

## Main statements

* `HigherCat.isNUpleSegal_comp_discrete_iff`
* `HigherCat.isEssentiallyConstant_comp_discrete_iff`
* `HigherCat.isNFoldSegal_comp_discrete_iff`
* `HigherCat.satisfiesCSS_comp_discrete_iff`
* `HigherCat.isCompleteNFoldSegal_underlyingSegal_two_comp_discrete_of_slices`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ} (V : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u)

/-- An n-uple simplicial space with discrete levels is an n-uple Segal space exactly when the
simplicial sets obtained by letting one index vary are strict Segal. -/
theorem isNUpleSegal_comp_discrete_iff :
    IsNUpleSegal (V ⋙ discrete) ↔
      ∀ (i : Fin n) (k : Fin n → SimplexCategory),
        SSet.IsStrictSegal ((sliceFunctor i k).op ⋙ V) :=
  forall₂_congr fun i k =>
    isSegalSpace_comp_discrete_iff_isStrictSegal ((sliceFunctor i k).op ⋙ V)

/-- An n-uple simplicial space with discrete levels is essentially constant exactly when all
its degeneracy maps from the level `(0, …, 0)` are bijective. -/
theorem isEssentiallyConstant_comp_discrete_iff :
    IsEssentiallyConstant (V ⋙ discrete) ↔
      ∀ k : Fin n → SimplexCategory, Function.Bijective (V.map (toZero k).op) :=
  forall_congr' fun k => isWeakEquivalence_discrete_map_iff (V.map (toZero k).op)

/-- An n-uple simplicial space with discrete levels is an n-fold Segal space exactly when the
simplicial sets obtained by letting one index vary are strict Segal and the degeneracy maps
behind an index `0` are bijective. -/
theorem isNFoldSegal_comp_discrete_iff :
    IsNFoldSegal (V ⋙ discrete) ↔
      (∀ (i : Fin n) (k : Fin n → SimplexCategory),
        SSet.IsStrictSegal ((sliceFunctor i k).op ⋙ V)) ∧
      ∀ (i : Fin n) (k l : Fin n → SimplexCategory),
        Function.Bijective (V.map ((freezeFunctor i k).map (toZero l)).op) :=
  and_congr (isNUpleSegal_comp_discrete_iff V) (forall₂_congr fun i k =>
    isEssentiallyConstant_comp_discrete_iff ((freezeFunctor i k).op ⋙ V))

/-- An n-uple simplicial space with discrete levels satisfies the completeness condition in
direction `i` exactly when the simplicial sets obtained by letting the `i`-th index vary, with
all later indices `0`, are complete Segal spaces when viewed as simplicial spaces with discrete
levels. -/
theorem satisfiesCSS_comp_discrete_iff (i : Fin n) :
    SatisfiesCSS (V ⋙ discrete) i ↔
      ∀ k : Fin n → SimplexCategory,
        IsCompleteSegalSpace (((sliceFunctor i (zeroAfter i k)).op ⋙ V) ⋙ discrete) :=
  Iff.rfl

/-- A criterion for the underlying 2-fold Segal space of a 2-uple simplicial space with discrete
levels to be a complete 2-fold Segal space, in terms of simplicial sets: letting either index
vary gives a strict Segal simplicial set, and a complete Segal space when the later indices
are `0`. -/
theorem isCompleteNFoldSegal_underlyingSegal_two_comp_discrete_of_slices
    (V : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u)
    (hS : ∀ (i : Fin 2) (k : Fin 2 → SimplexCategory),
      SSet.IsStrictSegal ((sliceFunctor i k).op ⋙ V))
    (hc : ∀ (i : Fin 2) (k : Fin 2 → SimplexCategory),
      IsCompleteSegalSpace (((sliceFunctor i (zeroAfter i k)).op ⋙ V) ⋙ discrete)) :
    IsCompleteNFoldSegal ((underlyingSegal 2).obj (V ⋙ discrete)) :=
  isCompleteNFoldSegal_underlyingSegal_two_comp_discrete V
    ((isNUpleSegal_comp_discrete_iff V).2 hS) hc

end HigherCat
