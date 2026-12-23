/-
The strings of 1-morphisms of the underlying n-fold Segal space, up to homotopy.
-/
import Canon.Lemmas.HigherCat.UnderlyingSegalZero

/-!
# The strings of 1-morphisms of the underlying n-fold Segal space

The natural map from the underlying n-fold Segal space of an n-uple simplicial space `X` to `X`
is a weak homotopy equivalence at the levels `(a, 0, …, 0)` whenever the levels of `X` are Kan
complexes: the underlying n-fold Segal space has the same spaces of strings of 1-morphisms, up to
homotopy.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The natural map from the underlying n-fold Segal space of `X` to `X` is a weak homotopy
equivalence at the levels `(a, 0, …, 0)` when the levels of `X` are Kan complexes. -/
theorem isWeakEquivalence_underlyingSegalCounit_app_strings {n : ℕ}
    (X : NUpleSimplicialSpace.{u} (n + 1)) (hX : ∀ k, SSet.KanComplex (X.obj k))
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (hk : (fun i : Fin n => k.unop i.succ) = zeroIndex n) :
    IsWeakEquivalence (((underlyingSegalCounit (n + 1)).app X).app k) := by
  cases n with
  | zero => exact isWeakEquivalence_id _
  | succ n =>
    have hS : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj k) :=
      fun a k => hX (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
    refine underlyingSegalCounit_induction n
      (P := fun _ η => IsWeakEquivalence ((η.app X).app k))
      (isWeakEquivalence_stepCounit_app_app _ X k ?_ ?_)
    · rw [hk]
      exact isWeakEquivalence_underlyingSegalCounit_app_zeroIndex _
        (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj (op (k.unop 0)))
        fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k'
    · rw [hk]
      refine isWeakEquivalence_restrictObjectsι_app_app_app _ hS _ _ ?_
      rw [hom_zeroIndex_ext (toZero _) (𝟙 (zeroIndex (n + 1))), op_id,
        CategoryTheory.Functor.map_id]
      exact isWeakEquivalence_id _

end HigherCat
