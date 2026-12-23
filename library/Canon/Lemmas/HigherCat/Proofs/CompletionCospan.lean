/-
Two completions of one diagram map to a third.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Lemmas.HigherCat.ObjectwiseExtension
import Canon.Lemmas.HigherCat.Proofs.RowCompletion

/-!
# Two completions of one diagram

Completions of fold Segal spaces are unique up to levelwise weak equivalence, and for diagrams of
fold Segal spaces this can be seen at once at all objects of the diagram.

## Main result

* `HigherCat.exists_cospan_of_isCompletion`: two completions of a diagram have levelwise weak
  equivalences to a third diagram, compatible with the completions on path components.
-/

universe u v w

open CategoryTheory

namespace HigherCat

/-- **Two completions of a diagram** have levelwise weak equivalences to a third diagram of Kan
complexes, compatible on path components with the maps to the completions. -/
theorem exists_cospan_of_isCompletion {J : Type v} [Category.{w} J] {n : ℕ}
    {Z T T' : J ⥤ NUpleSimplicialSpace.{u} (n + 1)} (c : Z ⟶ T) (c' : Z ⟶ T')
    (hc : ∀ j, IsCompletion (c.app j)) (hc' : ∀ j, IsCompletion (c'.app j)) :
    ∃ (U : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (f : T ⟶ U) (g : T' ⟶ U),
      (∀ j K, SSet.KanComplex ((U.obj j).obj K)) ∧
        (∀ j K, IsWeakEquivalence ((f.app j).app K)) ∧
          (∀ j K, IsWeakEquivalence ((g.app j).app K)) ∧ ∀ j K x,
            SSet.mapπ₀ (((c ≫ f).app j).app K) x = SSet.mapπ₀ (((c' ≫ g).app j).app K) x := by
  obtain ⟨L, η, hη⟩ := exists_functor_forall_isCompletion.{u} n
  have hL {T : J ⥤ NUpleSimplicialSpace.{u} (n + 1)} {c : Z ⟶ T}
      (hc : ∀ j, IsCompletion (c.app j)) (j : J) (K) :
      IsWeakEquivalence (((Functor.whiskerRight c L).app j).app K) ∧
        IsWeakEquivalence (((Functor.whiskerLeft T η).app j).app K) :=
    have hT := hη _ (hc j).2.1.1
    ⟨(hc j).isWeakEquivalence_app_map_completion η (hη _ (hc j).1) hT K,
      hT.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal (hc j).2.1 hT.2.1 K⟩
  obtain ⟨U, -, r, -, -, g, -, hU, -, hr, -, hg, hπ⟩ := exists_extension_of_levelwise
    (Functor.whiskerRight c L) (Functor.whiskerRight c' L) (𝟙 _) (fun j K => (hL hc j K).1)
    fun j K => (hL hc' j K).1
  refine ⟨U, Functor.whiskerLeft T η ≫ r, Functor.whiskerLeft T' η ≫ g, hU,
    fun j K => (hL hc j K).2.comp (hr j K), fun j K => (hL hc' j K).2.comp (hg j K),
    fun j K x => ?_⟩
  have e {T : J ⥤ NUpleSimplicialSpace.{u} (n + 1)} (c : Z ⟶ T) (s : T ⋙ L ⟶ U) :
      c ≫ Functor.whiskerLeft T η ≫ s =
        Functor.whiskerLeft Z η ≫ Functor.whiskerRight c L ≫ s := by
    ext j : 2
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ s.app j) (η.naturality (c.app j))).trans (Category.assoc _ _ _))
  have hm {V : J ⥤ NUpleSimplicialSpace.{u} (n + 1)} (s : Z ⋙ L ⟶ V) :
      SSet.mapπ₀ (((Functor.whiskerLeft Z η ≫ s).app j).app K) x =
        SSet.mapπ₀ ((s.app j).app K) (SSet.mapπ₀ (((Functor.whiskerLeft Z η).app j).app K) x) :=
    SSet.mapπ₀_comp_apply _ _ _
  rw [e, e, hm, hm]
  exact (hπ j K _).symm

end HigherCat
