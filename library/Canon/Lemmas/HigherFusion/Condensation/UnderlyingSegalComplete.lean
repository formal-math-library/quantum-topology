import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.UnderlyingSegalThreeComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalZero

/-!
# Completeness of the underlying n-fold Segal space

The underlying n-fold Segal space of an n-uple Segal space that satisfies the completeness
condition in every direction is a complete n-fold Segal space. No hypothesis is made on the
paths of its levels: at the lowest later index the step in the first direction and the natural
map to the n-uple space are weak equivalences.

## Main results

* `HigherFusion.Condensation.isCompleteNFoldSegal_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherFusion.Condensation

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- A level of the splitting in the first direction satisfies the completeness conditions of the
later directions. -/
theorem satisfiesCSS_splitFirst_obj (X : NUpleSimplicialSpace.{u} (n + 1)) (i : Fin n)
    (h : SatisfiesCSS X i.succ) (a : SimplexCategory) :
    SatisfiesCSS (((splitFirst n).obj X).obj (op a)) i := fun κ => by
  have hk := h ((consAt n a).obj κ)
  have e : zeroAfter i.succ ((consAt n a).obj κ) = (consAt n a).obj (zeroAfter i κ) :=
    funext (Fin.cases (if_neg (Fin.not_lt_zero _)) fun j =>
      if_congr Fin.succ_lt_succ_iff rfl rfl)
  rw [e, ← NUpleSimplicialSpace.slice_curry_obj] at hk
  exact hk

/-- At the lowest later index the step in the first direction keeps completeness in that
direction. -/
theorem isCompleteSegalSpace_underlyingSegal_restrictObjects
    (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (hR : ∀ a, IsNUpleSegal (((restrictObjects (n + 1)).obj S).obj a))
    (sS : IsCompleteSegalSpace (S ⋙ (evaluation _ _).obj (op (zeroIndex (n + 1))))) :
    IsCompleteSegalSpace (((restrictObjects (n + 1)).obj S ⋙ underlyingSegal (n + 1)) ⋙
      (evaluation _ _).obj (op (zeroIndex (n + 1)))) := by
  have hRK := fun a k => kanComplex_restrictObjects_obj_obj S hS a k
  let φ : ((restrictObjects (n + 1)).obj S ⋙ underlyingSegal (n + 1)) ⋙
      (evaluation _ _).obj (op (zeroIndex (n + 1))) ⟶
      S ⋙ (evaluation _ _).obj (op (zeroIndex (n + 1))) :=
    Functor.whiskerRight
      (Functor.whiskerLeft ((restrictObjects (n + 1)).obj S) (underlyingSegalCounit (n + 1)) ≫
        (restrictObjectsι (n + 1)).app S) _
  refine (isCompleteSegalSpace_iff_of_isWeakEquivalence φ (fun m => ?_)
    (fun m => ?_) fun m => hS _ _).2 sS
  · refine (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1) _ fun k => hRK _ k).comp
      (isWeakEquivalence_restrictObjectsι_app_app_app S hS _ _ ?_)
    change IsWeakEquivalence ((S.obj _).map (toZero (zeroIndex (n + 1))).op)
    rw [toZero_zeroIndex, op_id, CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  · exact (isNUpleSegal_underlyingSegal (n + 1) _ (fun k => hRK _ k) (hR _)).kanComplex_obj 0 _

/-- **The underlying n-fold Segal space of a complete n-uple Segal space is complete.** -/
theorem isCompleteNFoldSegal_underlyingSegal :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), (∀ k, SSet.KanComplex (X.obj k)) →
      IsNUpleSegal X → (∀ i, SatisfiesCSS X i) →
      IsCompleteNFoldSegal ((underlyingSegal n).obj X)
  | 0, X, hK, hX, hc => ⟨isNFoldSegal_underlyingSegal 0 X hK hX, fun k => hK _, hc⟩
  | 1, X, hK, hX, hc => ⟨isNFoldSegal_underlyingSegal 1 X hK hX, fun k => hK _, hc⟩
  | n + 2, X, hK, hX, hc => by
    have hF := isNFoldSegal_underlyingSegal (n + 2) X hK hX
    refine ⟨hF, fun k => hF.1.kanComplex_obj 0 k, fun i => ?_⟩
    let S := (splitFirst (n + 1)).obj X
    have hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k) :=
      fun a k => hK (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
    have hcol : ∀ (a : SimplexCategory) (i : Fin (n + 1)) (κ : Fin (n + 1) → SimplexCategory),
        IsSegalSpace ((S.obj (op a)).slice i κ) := fun a i κ => by
      have h := hX i.succ ((consAt (n + 1) a).obj κ)
      rw [← NUpleSimplicialSpace.slice_curry_obj] at h
      exact h
    have hR : ∀ a, IsNUpleSegal (((restrictObjects (n + 1)).obj S).obj a) := fun a i κ =>
      isSegalSpace_slice_restrictObjects_obj S a i κ (hS _ _) (hcol _ _ _) (hcol _ _ _)
    rw [underlyingSegal_add_two_obj]
    induction i using Fin.cases with
    | zero =>
      intro K
      refine isCompleteSegalSpace_slice_zero_joinFirst _ (zeroAfter 0 K) ?_
      have e : (fun j : Fin (n + 1) => zeroAfter 0 K j.succ) = zeroIndex (n + 1) :=
        funext fun j => if_pos (Fin.succ_pos j)
      have hX₀ := hc 0 K
      rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at hX₀
      rw [e] at hX₀ ⊢
      exact isCompleteSegalSpace_underlyingSegal_restrictObjects S hS hR hX₀
    | succ i =>
      intro K
      refine isCompleteSegalSpace_slice_succ_joinFirst _ i (zeroAfter i.succ K) ?_
      have e : (fun j : Fin (n + 1) => zeroAfter i.succ K j.succ) =
          zeroAfter i fun j => K j.succ :=
        funext fun j => if_congr Fin.succ_lt_succ_iff rfl rfl
      rw [e]
      exact (isCompleteNFoldSegal_underlyingSegal (n + 1) _
        (fun k => kanComplex_restrictObjects_obj_obj S hS _ k) (hR _) fun i' κ =>
          isCompleteSegalSpace_slice_restrictObjects_obj S _ i' _ (hS _ _)
            (satisfiesCSS_splitFirst_obj X i' (hc i'.succ) _ κ)
            (satisfiesCSS_splitFirst_obj X i' (hc i'.succ) _ κ)).2.2 i _

end HigherFusion.Condensation
