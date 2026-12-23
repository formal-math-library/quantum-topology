import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv

/-!
# Localisations at larger classes

A localisation at a class of edges is one at every larger class that it inverts.

## Main results

* `InfinityCat.isLocalizationAt_of_le`.
-/

universe u

open CategoryTheory Simplicial SSet MonoidalClosed
open CobordismGeneral.Localisation InfinityCat.LocalizationExistence

namespace InfinityCat

variable {A B : SSet.{u}}

/-- A localisation at `S` is a localisation at a larger class `T` if it inverts `T`. -/
theorem isLocalizationAt_of_le {S T : A _⦋1⦌ → Prop} {i : A ⟶ B} (hi : IsLocalizationAt S i)
    (hST : ∀ e, S e → T e) (hT : ∀ e, T e → B.IsInvertibleEdge (i.app _ e)) :
    IsLocalizationAt T i := by
  refine ⟨hT, fun E hE => ?_⟩
  obtain ⟨hfull, hfaith, hess⟩ := hi.2 E hE
  refine ⟨hfull, hfaith, fun G => ⟨fun h => ?_, fun h => (hess G).2 fun e he => h e (hST e he)⟩⟩
  obtain ⟨Y, ⟨m⟩⟩ := h
  obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ Y
  have h₀ : ((pre i).app E).app _ w = diagramVertex (i ≫ homOfVertex w) :=
    (congrArg _ (diagramVertex_homOfVertex_eq w).symm).trans (pre_app_diagramVertex _ _)
  refine LocalizationExistence.invertsEdges_of_iso (S := T)
    (G := diagramVertex (i ≫ homOfVertex w)) (G' := G) ?_ ?_
  · exact eqToIso (congrArg hoObj h₀.symm) ≪≫ m
  · rw [homOfVertex_diagramVertex_eq]
    exact fun e he => LocalizationExistence.isInvertibleEdge_app (homOfVertex w) (hT e he)

end InfinityCat
