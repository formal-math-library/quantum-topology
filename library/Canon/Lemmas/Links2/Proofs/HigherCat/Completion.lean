/-
The two notions of a completion of a `Γ`-object agree.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.CobordismLurie.Completion
import Canon.Lemmas.Links2.Proofs.HigherCat.SymmetricMonoidalComplete

/-!
# Completions of `Γ`-objects

The older notion of a completion of a diagram of n-fold Segal spaces asks for the universal
property of completions at each value; the official one asks each value to be a Dwyer–Kan
equivalence onto a complete space, and first lets the levels of the source be replaced up to weak
equivalence. The two agree exactly on the maps out of diagrams all of whose values are n-fold Segal
spaces in the older sense, and there the replacement is not needed.

## Main results

* `Published2.Links.HigherCat.isCompletion_iff`, `isCompletion_iff_and_kanComplex`: completions of
  one n-fold Segal space.
* `Published2.Links.HigherCat.gammaSpace_isCompletion_iff`: completions of `Γ`-objects.
* `Published2.Links.HigherCat.isCompletionOfGamma_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.Bridge

variable {n : ℕ}

/-- **The two notions of a completion of an n-fold Segal space agree**: a map out of a space with
Kan levels is universal among the maps to complete spaces exactly when it is a Dwyer–Kan
equivalence onto a complete one. -/
theorem isCompletion_iff_and_kanComplex {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y} :
    Canon.MultiSimplicialSpace.IsCompletion f ↔
      IsCompletion f ∧ ∀ K, SSet.KanComplex (X.obj K) := by
  constructor
  · exact fun h => ⟨⟨isNFoldSegal_of_canon h.isNFold, isCompleteNFoldSegal_of_canon h.isComplete,
      isDwyerKanEquivalence_of_universal h⟩, h.isNFold.isKan⟩
  · rintro ⟨h, hX⟩
    exact ⟨canon_isNFoldSegalSpace h.1 hX, isCompleteNFoldSegalSpace_iff.2 h.2.1, fun _ =>
      isWeakEquivalence_precomp_of_isCompletion_of_kan h hX fun K => h.2.1.2.1 K.unop⟩

/-- In a positive number of directions the two notions of a completion agree for all maps. -/
theorem isCompletion_iff {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y} :
    Canon.MultiSimplicialSpace.IsCompletion f ↔ IsCompletion f :=
  isCompletion_iff_and_kanComplex.trans
    (and_iff_left_of_imp fun h K => h.1.1.kanComplex_obj 0 K.unop)

/-- **The two notions of a completion of a `Γ`-object agree** on the maps out of diagrams all of
whose values are n-fold Segal spaces in the older sense, and these are the only maps that the
older notion admits. -/
theorem gammaSpace_isCompletion_iff {A B : Canon.GammaSpace.{u} n} {f : A ⟶ B} :
    Canon.GammaSpace.IsCompletion f ↔
      (∀ m, (A.level m).IsNFoldSegalSpace) ∧
        CobordismLurie.IsCompletionOfGamma ((gammaSpaceEquivalence n).functor.map f) := by
  refine ⟨fun h => ⟨fun m => (h.level m).isNFold, _, 𝟙 _, _, Category.id_comp _,
    fun m K => isWeakEquivalence_of_isIso _,
    fun m => (isCompletion_iff_and_kanComplex.1 (h.level m)).1⟩, ?_⟩
  rintro ⟨hA, P, j, i, e, hj, hi⟩
  refine ⟨fun m => ⟨hA m, isCompleteNFoldSegalSpace_iff.2 (hi m).2.1, fun Z hZ hZ' => ?_⟩⟩
  have := isWeakEquivalence_precomp_of_isCompletion (hj m) (hi m) hZ hZ'
  rwa [← NatTrans.comp_app, e] at this

/-- In a positive number of directions the official completions are the levelwise weak equivalences
followed by a completion in the older sense. -/
theorem isCompletionOfGamma_iff {A B : Canon.GammaSpace.{u} (n + 1)} {f : A ⟶ B} :
    CobordismLurie.IsCompletionOfGamma ((gammaSpaceEquivalence (n + 1)).functor.map f) ↔
      ∃ (P : Canon.GammaSpace.{u} (n + 1)) (j : A ⟶ P) (i : P ⟶ B), j ≫ i = f ∧
        Canon.IsLevelwiseWeakEquivalence j ∧ Canon.GammaSpace.IsCompletion i := by
  constructor
  · rintro ⟨P, j, i, e, hj, hi⟩
    let F := (gammaSpaceEquivalence.{u} (n + 1)).functor
    let ε := (gammaSpaceEquivalence.{u} (n + 1)).counitIso.app P
    obtain ⟨j₀, hj₀⟩ := F.map_surjective (j ≫ ε.inv)
    obtain ⟨i₀, hi₀⟩ := F.map_surjective (ε.hom ≫ i)
    refine ⟨_, j₀, i₀, F.map_injective ?_, fun p => ?_, gammaSpace_isCompletion_iff.2
      ⟨fun m => isNFoldSegalSpace_iff.2 ((hi m).1.of_iso (ε.symm.app m)), P, ε.hom, i, hi₀.symm,
        fun m K => isWeakEquivalence_of_isIso _, hi⟩⟩
    · rw [F.map_comp, hj₀, hi₀, Category.assoc, Iso.inv_hom_id_assoc, e]
    · have h : j₀.app p = (j.app p.1.card).app p.2 ≫ (ε.inv.app p.1.card).app p.2 :=
        congrArg (fun t => (t.app p.1.card).app p.2) hj₀
      exact h ▸ (isWeakEquivalence_iff _).2 ((hj _ _).comp
        (isWeakEquivalence_of_isIso ((ε.symm.app p.1.card).app p.2).hom))
  · rintro ⟨P, j, i, rfl, hj, hi⟩
    exact ⟨_, _, _, (Functor.map_comp _ _ _).symm, fun m K => (isWeakEquivalence_iff _).1 (hj _),
      fun m => isCompletion_iff.1 (hi.level m)⟩

end Published2.Links.HigherCat
