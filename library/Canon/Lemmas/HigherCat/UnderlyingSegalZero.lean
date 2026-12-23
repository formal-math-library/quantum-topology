/-
The objects of the underlying n-fold Segal space, up to homotopy.
-/
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# The space of objects of the underlying n-fold Segal space

The natural map from the underlying n-fold Segal space of an n-uple simplicial space `X` to `X`
is a weak homotopy equivalence at the level `(0, …, 0)` whenever the levels of `X` are Kan
complexes: the underlying n-fold Segal space has the same space of objects, up to homotopy.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The natural map from the underlying n-fold Segal space of `X` to `X` is a weak homotopy
equivalence at the level `(0, …, 0)` when the levels of `X` are Kan complexes. -/
theorem isWeakEquivalence_underlyingSegalCounit_app_zeroIndex :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), (∀ k, SSet.KanComplex (X.obj k)) →
      IsWeakEquivalence (((underlyingSegalCounit n).app X).app (op (zeroIndex n))) := by
  intro n
  induction n with
  | zero => exact fun _ _ => isWeakEquivalence_id _
  | succ m ih =>
    cases m with
    | zero => exact fun _ _ => isWeakEquivalence_id _
    | succ n =>
      intro X hX
      have hS : ∀ a k, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj k) :=
        fun a k => hX (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
      have hι : IsWeakEquivalence
          ((((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X)).app (op ⦋0⦌)).app
            (op (zeroIndex (n + 1)))) := by
        refine isWeakEquivalence_restrictObjectsι_app_app_app _ hS _ _ ?_
        have h : toZero (zeroIndex (n + 1)) = 𝟙 _ := hom_zeroIndex_ext _ _
        show IsWeakEquivalence ((((splitFirst (n + 1)).obj X).obj (op ⦋0⦌)).map
          (toZero (zeroIndex (n + 1))).op)
        rw [h, op_id, CategoryTheory.Functor.map_id]
        exact isWeakEquivalence_id _
      exact underlyingSegalCounit_induction n
        (P := fun _ η => IsWeakEquivalence ((η.app X).app (op (zeroIndex (n + 1 + 1)))))
        (isWeakEquivalence_stepCounit_app_app _ X (op (zeroIndex (n + 1 + 1)))
          (ih (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj (op ⦋0⦌))
            (fun k' => kanComplex_restrictObjects_obj_obj _ hS _ k')) hι)

end HigherCat
