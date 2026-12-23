/-
The rows of a diagram of fold simplicial spaces can be completed.
-/
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Existence
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.Lemmas.HigherCat.Proofs.RowCompletion

/-!
# Completions of all rows exist

The rows of a diagram of (n+1)-uple Segal spaces, which are Segal spaces in the first direction, can
be completed, each for itself, in a functorial way.

## Main results

* `HigherCat.exists_isCompletion_firstRow_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open AdditionalLemmas.Completion HigherCat.NUpleSimplicialSpace

namespace HigherCat

variable {n : ℕ}

/-- A map is a completion on a row if that is a Segal space in the source and a complete one in the
target, and if the map is fully faithful there and meets every path component of objects. -/
theorem isCompletion_firstRow_map {X X' : NUpleSimplicialSpace.{u} (n + 1)} {c : X ⟶ X'}
    {κ : Fin n → SimplexCategory} (hX : IsSegalSpace (X.curry ⋙ (evaluation _ _).obj (op κ)))
    (hX' : IsCompleteSegalSpace (X'.curry ⋙ (evaluation _ _).obj (op κ)))
    (h : IsFullyFaithful (Functor.whiskerRight (curryMap c) ((evaluation _ _).obj (op κ))))
    (hs : Function.Surjective (SSet.mapπ₀ (((curryMap c).app (op ⦋0⦌)).app (op κ)))) :
    IsCompletion ((firstRow κ).map c) := by
  obtain ⟨_, _, h₁⟩ := AdditionalLemmas.SegalCompletion.exists_completion.{u}
  obtain ⟨_, _, hη⟩ := exists_functor_isCompletion h₁ 0
  have h₀ : ∀ Y : NUpleSimplicialSpace.{u} 0, IsNFoldSegal Y := fun Y =>
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  refine isCompletion_of_isFullyFaithful hη (isNFoldSegal_of_curry (fun _ => hX) (fun _ => h₀ _)
    fun K => ?_) ⟨h₀ _, fun _ => hX.1 1, fun i => i.elim0⟩ (fun _ => hX') (fun _ => h) fun _ => hs
  have : IsIso (toZero K) := ⟨fun i => i.elim0, funext fun i => i.elim0, funext fun i => i.elim0⟩
  exact isWeakEquivalence_of_isIso _

/-- **All rows of a diagram of (n+1)-uple Segal spaces can be completed.** -/
theorem exists_isCompletion_firstRow_map {J : Type*} [Category* J]
    {D : J ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hD : ∀ j, IsNUpleSegal (D.obj j)) :
    ∃ (D' : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (c : D ⟶ D'),
      ∀ j (κ : Fin n → SimplexCategory), IsCompletion ((firstRow κ).map (c.app j)) := by
  obtain ⟨L, η, h⟩ := AdditionalLemmas.SegalCompletion.exists_completion.{u}
  obtain ⟨B, β, hβ⟩ := exists_functor_curry (n := n) (rowsUnit η)
  refine ⟨D ⋙ B, Functor.whiskerLeft D β, fun j κ => ?_⟩
  obtain ⟨e, he⟩ := hβ (D.obj j)
  have hX := (hD j).isSegalSpace_curry_comp_evaluation κ
  obtain ⟨h₁, h₂, h₃⟩ := h _ hX
  refine isCompletion_firstRow_map hX
    (h₁.of_iso (Functor.isoWhiskerRight e.symm ((evaluation _ _).obj (op κ)))) ?_ ?_
  · have h₄ : Functor.whiskerRight (curryMap (β.app (D.obj j))) ((evaluation _ _).obj (op κ)) ≫
        Functor.whiskerRight e.hom ((evaluation _ _).obj (op κ)) =
          η.app ((D.obj j).curry ⋙ (evaluation _ _).obj (op κ)) := by
      rw [← Functor.whiskerRight_comp, he]
      rfl
    have h₅ : IsFullyFaithful (Functor.whiskerRight e.hom ((evaluation _ _).obj (op κ))) :=
      isFullyFaithful_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
        (isWeakEquivalence_of_isIso _)
    exact h₅.comp_iff.1 (h₄ ▸ (isFullyFaithful_iff_forall_mapSpace (hX.1 0) (hX.1 1) (h₁.1.1 0)
      (h₁.1.1 1)).2 h₂)
  · have h₄ : ((curryMap (β.app (D.obj j))).app (op ⦋0⦌)).app (op κ) ≫
        (e.hom.app (op ⦋0⦌)).app (op κ) =
          (η.app ((D.obj j).curry ⋙ (evaluation _ _).obj (op κ))).app (op ⦋0⦌) :=
      NatTrans.congr_app (NatTrans.congr_app he (op ⦋0⦌)) (op κ)
    exact surjective_mapπ₀_of_comp_eq (h₄.trans (Category.id_comp _).symm)
      (isWeakEquivalence_of_isIso _).bijective_mapπ₀.1 (isWeakEquivalence_id _).bijective_mapπ₀.2 h₃

end HigherCat
