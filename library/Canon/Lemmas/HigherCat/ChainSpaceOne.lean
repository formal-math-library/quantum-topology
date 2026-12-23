import Canon.Lemmas.HigherCat.ChainSpace
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.InfinityCat.TruthValuesBim

/-!
# The uple space of chains for one tensor product

For one tensor product, the slices in the first direction of the uple space of chains of
composite monotone predicates are nerves of categories of algebras and bimodules in monotone
families of truth values, in which every isomorphism is an identity.  So every slice of this
2-uple simplicial space is a complete Segal space: it is a 2-uple Segal space and satisfies the
completeness condition in both directions, and its underlying 2-fold Segal space is complete.
Its lowest level is the set of truth values.

## Main definitions

* `PropFam.chainSliceIso`: the slices in the first direction as nerves.
* `PropFam.chainTypeZeroEquiv`: the chains at the lowest level are the truth values.

## Main results

* `Bim.isCompleteSegalSpace_nerve_comp_discrete`: the nerve of the category of algebras and
  bimodules in a semilattice is a complete Segal space.
* `PropFam.isCompleteSegalSpace_chainSpace_one_slice`: the slices are complete Segal spaces.
* `PropFam.isNUpleSegal_chainSpace_one`, `PropFam.chainSpace_one_satisfiesCSS`: the Segal and
  the completeness conditions.
* `PropFam.isCompleteNFoldSegal_underlyingSegal_chainSpace_one`: the underlying 2-fold Segal
  space is complete.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace InfinityCat

/-- The nerve of the category of algebras and bimodules in a semilattice, viewed as a simplicial
space with discrete levels, is a complete Segal space. -/
theorem Bim.isCompleteSegalSpace_nerve_comp_discrete (L : Type u) [SemilatticeSup L] :
    IsCompleteSegalSpace (nerve (Bim L) ⋙ discrete) :=
  (isCompleteSegalSpace_nerve_comp_discrete_iff (Bim L)).2 fun _ _ f _ =>
    Bim.eq_eqToHom_of_isIso f

namespace PropFam

/-- For one tensor product, the simplicial set of the chains indexed by `[m]` of composite
monotone predicates on the boxes of a varying object of `Δ¹` is the nerve of the category of
algebras and bimodules in the monotone families of truth values indexed by `[m]`. -/
noncomputable def chainSliceIso (I : Fin 1 → SimplexCategory) (m : SimplexCategory) :
    chainSlice.{u} (0 : Fin 1) I m ≅ nerve (Bim (ULift.{u} (Fin (m.len + 1) →o Prop))) :=
  NatIso.ofComponents
    (fun a => Equiv.toIso ((chainSetEquiv ((sliceFunctor 0 I).obj a.unop) m).trans
      (CompPred.bimEquiv.{u, u} ((sliceFunctor 0 I).obj a.unop) m.len)))
    fun {a b} f => by
      ext x
      exact CompPred.bimEquiv_eq_nerve_map
        ((DeltaN.lift.{u} 1).map ((sliceFunctor 0 I).map f.unop)) _ _ fun r ξ => Iff.rfl

/-- For one tensor product, the simplicial set of the chains indexed by `[m]` of composite
monotone predicates on the boxes of a varying object of `Δ¹`, with discrete levels, is a
complete Segal space. -/
theorem isCompleteSegalSpace_chainSlice_zero (I : Fin 1 → SimplexCategory)
    (m : SimplexCategory) : IsCompleteSegalSpace (chainSlice.{u} (0 : Fin 1) I m ⋙ discrete) :=
  IsCompleteSegalSpace.of_iso (Functor.isoWhiskerRight (chainSliceIso I m).symm discrete)
    (Bim.isCompleteSegalSpace_nerve_comp_discrete _)

/-- For one tensor product, every slice of the uple space of chains of composite monotone
predicates is a complete Segal space. -/
theorem isCompleteSegalSpace_chainSpace_one_slice (i : Fin 2) (K : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace ((chainSpace.{u} 1).slice i K) := by
  obtain rfl | rfl : i = (0 : Fin 1).castSucc ∨ i = Fin.last 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [chainSpace_slice_castSucc]
    exact isCompleteSegalSpace_chainSlice_zero _ _
  · exact isCompleteSegalSpace_chainSpace_slice_last K

/-- For one tensor product, the uple space of chains of composite monotone predicates is a
2-uple Segal space. -/
theorem isNUpleSegal_chainSpace_one : IsNUpleSegal (chainSpace.{u} 1) :=
  fun i K => (isCompleteSegalSpace_chainSpace_one_slice i K).1

/-- For one tensor product, the uple space of chains of composite monotone predicates
satisfies the completeness condition in both directions. -/
theorem chainSpace_one_satisfiesCSS (i : Fin 2) : SatisfiesCSS (chainSpace.{u} 1) i :=
  fun K => isCompleteSegalSpace_chainSpace_one_slice i (zeroAfter i K)

/-- For one tensor product, the 2-fold Segal space underlying the uple space of chains of
composite monotone predicates is complete. -/
theorem isCompleteNFoldSegal_underlyingSegal_chainSpace_one :
    IsCompleteNFoldSegal ((underlyingSegal 2).obj (chainSpace.{u} 1)) :=
  isCompleteNFoldSegal_underlyingSegal_two_comp_discrete (chainType.{u} 1)
    isNUpleSegal_chainSpace_one chainSpace_one_satisfiesCSS

/-- For one tensor product, the chains at the lowest level of the uple space of chains of
composite monotone predicates are the truth values: a chain there is one predicate on the one
box of the object `⦋0⦌` of `Δ¹`. -/
def chainTypeZeroEquiv : (chainType.{u} 1).obj (op (zeroIndex 2)) ≃ Prop where
  toFun c := CompPred.zeroOrderIso (chainEquiv (zeroIndex 2) c 0)
  invFun p := (chainEquiv (zeroIndex 2)).symm (OrderHom.const _ (CompPred.zeroOrderIso.symm p))
  left_inv c := (chainEquiv (zeroIndex 2)).symm_apply_eq.2 (OrderHom.ext _ _ (funext fun r => by
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact CompPred.zeroOrderIso.symm_apply_apply _))
  right_inv _ := rfl

end PropFam

end InfinityCat
