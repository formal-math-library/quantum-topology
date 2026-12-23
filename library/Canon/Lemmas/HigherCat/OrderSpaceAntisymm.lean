import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# Completeness of the nerve of a preorder

The nerve of a preorder, as a simplicial space with discrete levels, is a complete Segal space
exactly when the preorder is antisymmetric: its invertible arrows are the pairs of elements
related in both directions, and completeness asks that these be identities.  For a preordered
commutative monoid this says when the values of the functor from Segal's category that it
gives are complete.

## Main results

* `HigherCat.isCompleteSegalSpace_orderSpace_iff`: the nerve of a preorder is complete exactly
  when the preorder is antisymmetric.
* `HigherCat.isCompleteNFoldSegal_orderedGamma_obj`: the values of the functor of a preordered
  commutative monoid whose preorder is antisymmetric are complete 1-fold Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

section OrderSpace

variable (P : Type u) [Preorder P]

/-- The nerve of a preorder, with discrete levels, is a complete Segal space exactly when two
elements related in both directions are equal. -/
theorem isCompleteSegalSpace_orderSpace_iff :
    IsCompleteSegalSpace (orderSpace P) ↔ ∀ a b : P, a ≤ b → b ≤ a → a = b := by
  rw [isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible (orderNerve P)]
  constructor
  · rintro ⟨-, h⟩ a b hab hba
    have hinv : IsInvertible (orderSpace P) (orderNerve.edge a b hab) :=
      (HoArrow.isIso_ofEdge_iff _).1 ((HoArrow.isIso_iff_hi_le_lo (leArrow a b hab)).2 hba)
    obtain ⟨v, hv⟩ := (h _).1 hinv
    have e0 := congrArg (fun c : Fin 2 →o P => c 0) hv
    have e1 := congrArg (fun c : Fin 2 →o P => c 1) hv
    exact e0.symm.trans e1
  · intro h
    refine ⟨inferInstance, fun e => ⟨fun hinv => ?_, ?_⟩⟩
    · rw [orderNerve.edge_eta e] at hinv ⊢
      have hba := (HoArrow.isIso_iff_hi_le_lo (leArrow _ _ _)).1
        ((HoArrow.isIso_ofEdge_iff _).2 hinv)
      rw [leArrow_hi, leArrow_lo] at hba
      refine ⟨orderNerve.vertex ((show Fin 2 →o P from e) 0), ?_⟩
      apply OrderHom.ext
      funext i
      fin_cases i
      · rfl
      · exact h _ _ ((show Fin 2 →o P from e).monotone (by decide)) hba
    · rintro ⟨v, rfl⟩
      have hv : (orderNerve P).σ (0 : Fin 1) v =
          orderNerve.edge (orderNerve.pt v) (orderNerve.pt v) le_rfl := by
        apply OrderHom.ext
        funext i
        fin_cases i <;> rfl
      rw [hv]
      exact (HoArrow.isIso_ofEdge_iff _).1
        ((HoArrow.isIso_iff_hi_le_lo (leArrow _ _ le_rfl)).2 le_rfl)

end OrderSpace

section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The values of the functor from Segal's category given by a preordered commutative monoid
whose preorder is antisymmetric are complete 1-fold Segal spaces: chains of elements related in
both directions are equal. -/
theorem isCompleteNFoldSegal_orderedGamma_obj (h : ∀ x y : M, x ≤ y → y ≤ x → x = y)
    (m : SegalGamma) : IsCompleteNFoldSegal ((orderedGamma M).obj m) :=
  (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).2
    ((isCompleteSegalSpace_orderSpace_iff _).2 fun _ _ hcc' hc'c =>
      Subtype.ext (funext fun i => funext fun j => h _ _ (hcc' i j) (hc'c i j)))

end Ordered

end HigherCat
