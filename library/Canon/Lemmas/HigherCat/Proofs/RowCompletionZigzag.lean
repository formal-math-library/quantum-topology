/-
Completion of the rows, then the underlying n-fold Segal space, for diagrams.
-/
import Canon.Lemmas.HigherCat.Proofs.CompletionZigzag
import Canon.Lemmas.HigherCat.Proofs.RowCompletion

/-!
# Completion of the rows of a diagram

A diagram of n-uple Segal spaces has two completions: one completes the rows first, the Segal spaces
in the first direction, and takes the underlying n-fold Segal spaces then, or one completes the
underlying n-fold Segal spaces.  If the values are complete in the later directions, the two are
joined by natural weak equivalences.

## Main results

* `HigherCat.areWeaklyEquivalent_uncurry_of_rows`
-/

universe u v w

open CategoryTheory CobordismProgram

namespace HigherCat

variable {n : ℕ} {J : Type w} [Category.{v} J] {D D' Y B : J ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1)}

/-- The levels of an (n+1)-uple simplicial space with Segal spaces as rows are Kan complexes. -/
theorem kanComplex_obj_of_firstRow {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : ∀ κ, IsNFoldSegal ((firstRow κ).obj X)) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (X.obj K) :=
  (congrArg (fun L => SSet.KanComplex (X.obj (Opposite.op L))) (consAt_obj_succ K.unop)).mp
    ((h fun a => K.unop a.succ).1.kanComplex_obj 0 fun _ => K.unop 0)

/-- A map from a diagram of n-uple Segal spaces that completes their rows gives completions of the
underlying n-fold Segal spaces, if the diagram is weakly equivalent to one that is complete in the
later directions. -/
theorem isCompletion_underlyingSegal_map_app_of_rows (φ : D ⟶ Y) (c : D ⟶ D')
    (hY : ∀ j, IsNUpleSegal (Y.obj j)) (hY₁ : ∀ j (a : Fin (n + 1)), SatisfiesCSS (Y.obj j) a.succ)
    (hφ : ∀ j K, IsWeakEquivalence ((φ.app j).app K))
    (hc : ∀ j κ, IsCompletion ((firstRow κ).map (c.app j))) (j : J) :
    IsCompletion ((underlyingSegal (n + 1 + 1)).map (c.app j)) := by
  have kD := kanComplex_obj_of_firstRow fun κ => (hc j κ).1
  have kY : ∀ K, SSet.KanComplex ((Y.obj j).obj K) := fun K => (hY j).kanComplex_obj 0 K.unop
  refine isCompletion_underlyingSegal_map_of_rows
    ((isNUpleSegal_iff_of_levelwise (φ.app j) kD kY (hφ j)).2 (hY j)) (fun a k => ?_) (hc j)
  exact (isCompleteSegalSpace_iff_of_levelwise
    (Functor.whiskerLeft (sliceFunctor a.succ (zeroAfter a.succ k)).op (φ.app j)) (fun _ => kD _)
      (fun _ => kY _) fun _ => hφ j _).2 (hY₁ j a k)

/-- **Completing the rows first.**  Let `Y` be a diagram of n-uple Segal spaces that satisfy the
completeness condition in the later directions, `D` a diagram with a natural weak equivalence to
`Y`, and `c : D ⟶ D'` a map that completes every row of every value.  Then the n-fold Segal spaces
underlying `D'` are complete, and they are joined by natural weak equivalences to every completion
of the n-fold Segal spaces underlying `Y`. -/
theorem areWeaklyEquivalent_uncurry_of_rows (φ : D ⟶ Y) (c : D ⟶ D')
    (i : Y ⋙ underlyingSegal (n + 1 + 1) ⟶ B)
    (hY : ∀ j, IsNUpleSegal (Y.obj j)) (hY₁ : ∀ j (a : Fin (n + 1)), SatisfiesCSS (Y.obj j) a.succ)
    (hφ : ∀ j K, IsWeakEquivalence ((φ.app j).app K))
    (hc : ∀ j κ, IsCompletion ((firstRow κ).map (c.app j))) (hi : ∀ j, IsCompletion (i.app j)) :
    AreWeaklyEquivalent (Functor.uncurry.obj (D' ⋙ underlyingSegal (n + 1 + 1)))
      (Functor.uncurry.obj B) := by
  have kY : ∀ j K, SSet.KanComplex ((Y.obj j).obj K) := fun j K =>
    (hY j).kanComplex_obj 0 K.unop
  have kD := fun j => kanComplex_obj_of_firstRow fun κ => (hc j κ).1
  exact areWeaklyEquivalent_uncurry_of_isCompletion (𝟙 (D ⋙ underlyingSegal (n + 1 + 1)))
    (Functor.whiskerRight c (underlyingSegal (n + 1 + 1)))
    (Functor.whiskerRight φ (underlyingSegal (n + 1 + 1))) i (fun _ _ => isWeakEquivalence_id _)
    (isCompletion_underlyingSegal_map_app_of_rows φ c hY hY₁ hφ hc)
    (fun j => isWeakEquivalence_underlyingSegal_map_app _ _ _ _ (kD j) (kY j) (hφ j)) hi

end HigherCat
