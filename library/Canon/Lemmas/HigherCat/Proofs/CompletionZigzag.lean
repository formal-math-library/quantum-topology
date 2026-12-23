import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent

/-!
# Completions of weakly equivalent diagrams

Two diagrams of `N`-uple simplicial spaces that are joined by natural weak equivalences have weakly
equivalent completions: the completion of the underlying `N`-fold Segal spaces, value by value, is
determined by the diagram up to natural weak equivalence.

## Main results

* `HigherCat.areWeaklyEquivalent_uncurry_of_underlyingSegal`
-/

universe u v w

open CategoryTheory CobordismProgram

namespace HigherCat

variable {N : ℕ} {J : Type w} [Category.{v} J]

/-- Completions, value by value, of replacements of one diagram are weakly equivalent. -/
theorem areWeaklyEquivalent_uncurry_of_isCompletion {A P B P' B' : J ⥤ NUpleSimplicialSpace.{u} N}
    (j : A ⟶ P) (i : P ⟶ B) (j' : A ⟶ P') (i' : P' ⟶ B')
    (hj : ∀ k K, IsWeakEquivalence ((j.app k).app K)) (hi : ∀ k, IsCompletion (i.app k))
    (hj' : ∀ k K, IsWeakEquivalence ((j'.app k).app K)) (hi' : ∀ k, IsCompletion (i'.app k)) :
    AreWeaklyEquivalent (Functor.uncurry.obj B) (Functor.uncurry.obj B') := by
  refine (Bridge.iff_of_isCompletion
    (H := fun X => AreWeaklyEquivalent (Functor.uncurry.obj B) (Functor.uncurry.obj X))
    (fun {X Y} f _ _ hf => ?_) j i j' i' hj hi hj' hi').1 (.refl _)
  have h : AreWeaklyEquivalent (Functor.uncurry.obj X) (Functor.uncurry.obj Y) :=
    .rel _ _ ⟨Functor.uncurry.map f, fun x => hf _ _⟩
  exact ⟨fun h' => h'.trans _ _ _ h, fun h' => h'.trans _ _ _ (h.symm _ _)⟩

/-- Let `Z` and `Z'` be diagrams of `N`-uple simplicial spaces with Kan complexes as levels, joined
by natural weak equivalences.  Then completions, value by value, of the `N`-fold Segal spaces
underlying them are weakly equivalent. -/
theorem areWeaklyEquivalent_uncurry_of_underlyingSegal {Z Z' B B' : J ⥤ NUpleSimplicialSpace.{u} N}
    (h : AreWeaklyEquivalent (Functor.uncurry.obj Z) (Functor.uncurry.obj Z'))
    (hZ : ∀ k K, SSet.KanComplex ((Z.obj k).obj K))
    (hZ' : ∀ k K, SSet.KanComplex ((Z'.obj k).obj K))
    (i : Z ⋙ underlyingSegal N ⟶ B) (hi : ∀ k, IsCompletion (i.app k))
    (i' : Z' ⋙ underlyingSegal N ⟶ B') (hi' : ∀ k, IsCompletion (i'.app k)) :
    AreWeaklyEquivalent (Functor.uncurry.obj B) (Functor.uncurry.obj B') := by
  obtain ⟨R, η, hR, hη⟩ := exists_kanReplacement_functor.{u} N
  -- the Segal spaces underlying the Kan replacement of a diagram
  let S (F : J × (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) : J ⥤ NUpleSimplicialSpace.{u} N :=
    Functor.curry.obj F ⋙ R ⋙ underlyingSegal N
  have hS F k K : SSet.KanComplex (((S F).obj k).obj K) :=
    kanComplex_underlyingSegal_obj N _ (fun _ => hR _ _) K
  -- every diagram of Segal spaces has a completion
  have hex (X : J ⥤ NUpleSimplicialSpace.{u} N) (hX : ∀ k, IsNFoldSegal (X.obj k))
      (kX : ∀ k K, SSet.KanComplex ((X.obj k).obj K)) :
      ∃ (C : J ⥤ NUpleSimplicialSpace.{u} N) (c : X ⟶ C), ∀ k, IsCompletion (c.app k) := by
    obtain ⟨L, c, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} N
    refine ⟨X ⋙ L, Functor.whiskerLeft X c, fun k => ?_⟩
    have h := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (Bridge.canon_isNFoldSegalSpace (hX k) (kX k)) (hL _).1 (hL _).2
    exact ⟨hX k, Bridge.isCompleteNFoldSegal_of_canon h.isComplete,
      isDwyerKanEquivalence_of_universal h⟩
  -- a natural weak equivalence gives one of the underlying Segal spaces
  let f {F G : J × (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (τ : F ⟶ G) : S F ⟶ S G :=
    Functor.whiskerRight (Functor.curry.map τ) (R ⋙ underlyingSegal N)
  have hf {F G : J × (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (τ : F ⟶ G)
      (hτ : ∀ x, IsWeakEquivalence (τ.app x)) (k K) : IsWeakEquivalence (((f τ).app k).app K) :=
    isWeakEquivalence_underlyingSegal_map_app N _ _ _ (hR _) (hR _)
      (fun _ => (isWeakEquivalence_map_app_iff hη _ _).2 (hτ _)) K
  have hseg {F G : J × (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (hFG : AreWeaklyEquivalent F G) :
      (∀ k, IsNFoldSegal ((S F).obj k)) ↔ ∀ k, IsNFoldSegal ((S G).obj k) := by
    induction hFG with
    | rel F G h =>
      obtain ⟨τ, hτ⟩ := h
      exact forall_congr' fun k =>
        isNFoldSegal_iff_of_levelwise ((f τ).app k) (hS F k) (hS G k) (hf τ hτ k)
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have key {F G : J × (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (hFG : AreWeaklyEquivalent F G) :
      ∀ {C C' : J ⥤ NUpleSimplicialSpace.{u} N} (c : S F ⟶ C) (c' : S G ⟶ C'),
        (∀ k, IsCompletion (c.app k)) → (∀ k, IsCompletion (c'.app k)) →
          AreWeaklyEquivalent (Functor.uncurry.obj C) (Functor.uncurry.obj C') := by
    induction hFG with
    | rel F G h =>
      obtain ⟨τ, hτ⟩ := h
      exact fun c c' hc hc' => areWeaklyEquivalent_uncurry_of_isCompletion (𝟙 _) c (f τ) c'
        (fun _ _ => isWeakEquivalence_id _) hc (hf τ hτ) hc'
    | refl F =>
      exact fun c c' hc hc' => areWeaklyEquivalent_uncurry_of_isCompletion (𝟙 _) c (𝟙 _) c'
        (fun _ _ => isWeakEquivalence_id _) hc (fun _ _ => isWeakEquivalence_id _) hc'
    | symm _ _ _ ih => exact fun c c' hc hc' => (ih c' c hc' hc).symm
    | trans F G H hFG _ ih ih' =>
      intro C C' c c' hc hc'
      obtain ⟨D, d, hd⟩ := hex (S G) ((hseg hFG).1 fun k => (hc k).1) (hS G)
      exact (ih c d hc hd).trans _ _ _ (ih' d c' hd hc')
  have hstart {Z B : J ⥤ NUpleSimplicialSpace.{u} N} (hZ : ∀ k K, SSet.KanComplex ((Z.obj k).obj K))
      (i : Z ⋙ underlyingSegal N ⟶ B) (hi : ∀ k, IsCompletion (i.app k)) :
      ∃ (C : J ⥤ NUpleSimplicialSpace.{u} N) (c : S (Functor.uncurry.obj Z) ⟶ C),
        (∀ k, IsCompletion (c.app k)) ∧
          AreWeaklyEquivalent (Functor.uncurry.obj B) (Functor.uncurry.obj C) := by
    let a : Z ⋙ underlyingSegal N ⟶ S (Functor.uncurry.obj Z) :=
      Functor.whiskerRight (Functor.currying.unitIso.hom.app Z ≫
        Functor.whiskerLeft (Functor.curry.obj (Functor.uncurry.obj Z)) η) (underlyingSegal N)
    have ha k K : IsWeakEquivalence ((a.app k).app K) :=
      isWeakEquivalence_underlyingSegal_map_app N _ _ _ (hZ k) (hR _) (fun K => by
        rw [NatTrans.comp_app, NatTrans.comp_app]
        exact (isWeakEquivalence_of_isIso _).comp (hη _ _)) K
    obtain ⟨C, c, hc⟩ := hex (S (Functor.uncurry.obj Z)) (fun k =>
      (isNFoldSegal_iff_of_levelwise (a.app k) (kanComplex_underlyingSegal_obj N _ (hZ k))
        (hS _ k) (ha k)).1 (hi k).1) (hS _)
    exact ⟨C, c, hc, areWeaklyEquivalent_uncurry_of_isCompletion (𝟙 _) i a c
      (fun _ _ => isWeakEquivalence_id _) hi ha hc⟩
  obtain ⟨C, c, hc, hBC⟩ := hstart hZ i hi
  obtain ⟨C', c', hc', hBC'⟩ := hstart hZ' i' hi'
  exact hBC.trans _ _ _ ((key h c c' hc hc').trans _ _ _ (hBC'.symm _ _))

end HigherCat
