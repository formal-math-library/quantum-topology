import Canon.Lemmas.HigherCat.UnderlyingSegalThreeComplete

/-!
# The last direction of the underlying fold Segal space

If an (n+1)-uple simplicial space is complete in the last direction, for all values of the other
indices, then so is its underlying (n+1)-fold Segal space: the objects that are discarded are cut
out by homotopy fibre products of complete Segal spaces.

## Main results

* `HigherCat.isCompleteSegalSpace_slice_last_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- **Completeness in the last direction** passes to the underlying fold Segal space. -/
theorem isCompleteSegalSpace_slice_last_underlyingSegal (n : ℕ)
    (X : NUpleSimplicialSpace.{u} (n + 1))
    (h : ∀ K, IsCompleteSegalSpace (X.slice (Fin.last n) K)) (K : Fin (n + 1) → SimplexCategory) :
    IsCompleteSegalSpace (((underlyingSegal (n + 1)).obj X).slice (Fin.last n) K) := by
  induction n with
  | zero => exact h K
  | succ n ih =>
    have hS (a : SimplexCategory) (κ : Fin (n + 1) → SimplexCategory) : IsCompleteSegalSpace
        ((((splitFirst (n + 1)).obj X).obj (op a)).slice (Fin.last n) κ) := by
      have h : IsCompleteSegalSpace (X.slice (Fin.last n).succ ((consAt (n + 1) a).obj κ)) := h _
      rw [← NUpleSimplicialSpace.slice_curry_obj] at h
      exact h
    have h₀ : SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj (op ⦋0⦌)).obj
        (op (zeroIndex (n + 1)))) := by
      have e : (sliceFunctor (Fin.last n) (zeroIndex (n + 1))).obj ⦋0⦌ = zeroIndex (n + 1) :=
        funext fun j => by
          by_cases hj : j = Fin.last n <;> simp [sliceFunctor, zeroIndex, hj]
      exact e ▸ (hS ⦋0⦌ (zeroIndex (n + 1))).1.1 0
    rw [underlyingSegal_add_two_obj]
    exact isCompleteSegalSpace_slice_succ_joinFirst _ (Fin.last n) K (ih _ (fun κ =>
      isCompleteSegalSpace_slice_restrictObjects_obj _ _ _ κ h₀ (hS _ κ) (hS _ κ)) _)

end HigherCat
