import Canon.Lemmas.Checks.Proofs.HigherCat.CompleteEquivalences
import Canon.Lemmas.HigherCat.Proofs.CompletionZigzag

/-!
# Diagrams of complete fold Segal spaces need no completion

Completeness of the `N`-fold Segal spaces underlying a diagram of `N`-uple simplicial spaces passes
along natural weak equivalences, and a completion of a complete `N`-fold Segal space is a levelwise
weak equivalence.

## Main results

* `HigherCat.IsCompleteNFoldSegal.isCompletion_iff`
* `HigherCat.isCompleteNFoldSegal_underlyingSegal_iff`
-/

universe u v w

open CategoryTheory CobordismProgram

namespace HigherCat

variable {N : ℕ}

/-- **The completions of a complete `N`-fold Segal space are the levelwise weak equivalences** to
`N`-uple simplicial spaces with Kan complexes as levels. -/
theorem IsCompleteNFoldSegal.isCompletion_iff {X B : NUpleSimplicialSpace.{u} N}
    (hX : IsCompleteNFoldSegal X) (i : X ⟶ B) :
    IsCompletion i ↔ (∀ K, SSet.KanComplex (B.obj K)) ∧ ∀ K, IsWeakEquivalence (i.app K) := by
  refine ⟨fun h => ⟨fun K => h.2.1.2.1 K.unop,
    (Checks.HomotopyCategory.isDwyerKanEquivalence_iff_forall_isWeakEquivalence hX h.2.1 i).1
      h.2.2⟩, fun ⟨kB, h⟩ => ?_⟩
  have hB := (isCompleteNFoldSegal_iff_of_levelwise i (fun K => hX.2.1 K.unop) kB h).1 hX
  exact ⟨hX.1, hB,
    (Checks.HomotopyCategory.isDwyerKanEquivalence_iff_forall_isWeakEquivalence hX hB i).2 h⟩

/-- Let `Z` and `Z'` be diagrams of `N`-uple simplicial spaces with Kan complexes as levels, joined
by natural weak equivalences.  The `N`-fold Segal spaces underlying `Z` are complete if and only if
those underlying `Z'` are. -/
theorem isCompleteNFoldSegal_underlyingSegal_iff {J : Type w} [Category.{v} J]
    {Z Z' : J ⥤ NUpleSimplicialSpace.{u} N}
    (h : AreWeaklyEquivalent (Functor.uncurry.obj Z) (Functor.uncurry.obj Z'))
    (hZ : ∀ k K, SSet.KanComplex ((Z.obj k).obj K))
    (hZ' : ∀ k K, SSet.KanComplex ((Z'.obj k).obj K)) (k : J) :
    IsCompleteNFoldSegal ((underlyingSegal N).obj (Z.obj k)) ↔
      IsCompleteNFoldSegal ((underlyingSegal N).obj (Z'.obj k)) := by
  obtain ⟨R, η, hR, hη⟩ := exists_kanReplacement_functor.{u} N
  have step {X Y : NUpleSimplicialSpace.{u} N} (f : X ⟶ Y) (hX : ∀ K, SSet.KanComplex (X.obj K))
      (hY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
      IsCompleteNFoldSegal ((underlyingSegal N).obj X) ↔
        IsCompleteNFoldSegal ((underlyingSegal N).obj Y) :=
    isCompleteNFoldSegal_iff_of_levelwise _ (kanComplex_underlyingSegal_obj N _ hX)
      (kanComplex_underlyingSegal_obj N _ hY) (isWeakEquivalence_underlyingSegal_map_app N _ _ f hX
        hY hf)
  have key {F G : J × (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (hFG : AreWeaklyEquivalent F G) :
      IsCompleteNFoldSegal ((underlyingSegal N).obj (R.obj ((Functor.curry.obj F).obj k))) ↔
        IsCompleteNFoldSegal ((underlyingSegal N).obj (R.obj ((Functor.curry.obj G).obj k))) := by
    induction hFG with
    | rel F G h =>
      obtain ⟨τ, hτ⟩ := h
      exact step (R.map ((Functor.curry.map τ).app k)) (hR _) (hR _)
        fun _ => (isWeakEquivalence_map_app_iff hη _ _).2 (hτ _)
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have start {Z : J ⥤ NUpleSimplicialSpace.{u} N} (hZ : ∀ k K, SSet.KanComplex ((Z.obj k).obj K)) :
      IsCompleteNFoldSegal ((underlyingSegal N).obj (Z.obj k)) ↔ IsCompleteNFoldSegal
        ((underlyingSegal N).obj (R.obj ((Functor.curry.obj (Functor.uncurry.obj Z)).obj k))) :=
    step ((Functor.currying.unitIso.hom.app Z).app k ≫ η.app _) (hZ k) (hR _) fun K => by
      rw [NatTrans.comp_app]
      exact (isWeakEquivalence_of_isIso _).comp (hη _ _)
  exact (start hZ).trans ((key h).trans (start hZ').symm)

end HigherCat
