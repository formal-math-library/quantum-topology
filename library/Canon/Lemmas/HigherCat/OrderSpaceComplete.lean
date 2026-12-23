import Canon.HigherCat.Extension
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# Partial orders as complete Segal spaces

The nerve of a partial order `P`, with discrete levels, is a complete Segal space: an arrow of
it is invertible exactly when the inequality it comes from can be reversed, and then its two
ends are equal. A complete Segal space, extended by a constant second direction, is a complete
2-fold Segal space; so a partial order is an `(∞, 2)`-category with identity 2-morphisms only.

## Main results

* `HigherCat.isInvertible_orderSpace_edge_iff`
* `HigherCat.isCompleteSegalSpace_orderSpace`
* `HigherCat.isCompleteNFoldSegal_extension_ofSimplicial`
* `HigherCat.isCompleteNFoldSegal_extension_orderSpace`
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-- In the nerve of a partial order, the arrow of an inequality `p ≤ q` is invertible exactly
when it is degenerate, that is, when `p = q`. -/
theorem isInvertible_orderSpace_edge_iff {P : Type u} [PartialOrder P] (p q : P) (hpq : p ≤ q) :
    IsInvertible (orderSpace P) (orderNerve.edge p q hpq) ↔
      ∃ v, (orderNerve P).σ (0 : Fin 1) v = orderNerve.edge p q hpq := by
  have key : IsInvertible (orderSpace P) (orderNerve.edge p q hpq) ↔ q ≤ p :=
    (HoArrow.isIso_ofEdge_iff (X := orderSpace P) _).symm.trans
      (HoArrow.isIso_iff_hi_le_lo (leArrow p q hpq))
  rw [key]
  constructor
  · intro hqp
    obtain rfl := le_antisymm hpq hqp
    refine ⟨orderNerve.vertex p, ?_⟩
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl
  · rintro ⟨v, hv⟩
    have h0 := congrArg (fun c : Fin 2 →o P => c 0) hv
    have h1 := congrArg (fun c : Fin 2 →o P => c 1) hv
    exact (h1.symm.trans h0).le

/-- The nerve of a partial order, with discrete levels, is a complete Segal space: an
invertible arrow joins two elements related in both directions, which are equal. -/
theorem isCompleteSegalSpace_orderSpace (P : Type u) [PartialOrder P] :
    IsCompleteSegalSpace (orderSpace P) := by
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible (orderNerve P)).2
    ⟨inferInstance, fun e => ?_⟩
  rw [orderNerve.edge_eta e]
  exact isInvertible_orderSpace_edge_iff _ _ _

/-- The 2-uple simplicial space `(k, l) ↦ X_k` that extends a complete Segal space `X` by a
constant second direction is a complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_extension_ofSimplicial {X : SimplicialObject SSet.{u}}
    (h : IsCompleteSegalSpace X) : IsCompleteNFoldSegal (ofSimplicial.obj X).extension := by
  refine ⟨⟨fun i k => ?_, fun i k l => ?_⟩, fun k => h.1.1 (k 0).len, fun i k => ?_⟩
  · fin_cases i
    · exact h.1
    · have := h.1.1 (k 0).len
      exact (extension_slice_one X k).symm ▸ isSegalSpace_const _
  · fin_cases i <;> exact isWeakEquivalence_of_eq_id _ rfl (X.map_id _)
  · fin_cases i
    · exact h
    · exact (extension_slice_one X _).symm ▸ (isCompleteSegalSpace_const_iff _).2 (h.1.1 _)

/-- A partial order, regarded as a 2-uple simplicial space that is constant in its second
direction, is a complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_extension_orderSpace (P : Type u) [PartialOrder P] :
    IsCompleteNFoldSegal (ofSimplicial.obj (orderSpace P)).extension :=
  isCompleteNFoldSegal_extension_ofSimplicial (isCompleteSegalSpace_orderSpace P)

end HigherCat
