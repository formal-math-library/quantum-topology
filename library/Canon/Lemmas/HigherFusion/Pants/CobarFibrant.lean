import Canon.Lemmas.HigherCat.CobarEvaluation
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# The cobar resolution is injectively fibrant

Maps into the cobar resolution of a diagram `G` are the homotopy coherent transformations to `G`. If
the values of `G` are Kan complexes, these extend along levelwise monomorphisms that are levelwise
weak homotopy equivalences.

## Main results

* `HigherFusion.isInjectivelyFibrant_of_retract`
* `HigherFusion.isInjectivelyFibrant_cobar`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat
open Published3 (IsInjectivelyFibrant)

namespace HigherFusion

/-- A retract of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_of_retract {J : Type v} [Category J] {X Y : J ⥤ SSet.{u}}
    (h : IsInjectivelyFibrant Y) {s : X ⟶ Y} {r : Y ⟶ X} (hs : s ≫ r = 𝟙 X) :
    IsInjectivelyFibrant X := fun A B i _ hi f => by
  obtain ⟨g, hg⟩ := h i hi (f ≫ s)
  exact ⟨g ≫ r, by rw [← Category.assoc, hg, Category.assoc, hs, Category.comp_id]⟩

/-- The cobar resolution of a diagram of Kan complexes is injectively fibrant. -/
theorem isInjectivelyFibrant_cobar {J : Type} [SmallCategory J] {G : J ⥤ SSet.{u}}
    (hG : ∀ j, SSet.KanComplex (G.obj j)) : IsInjectivelyFibrant (cobar G) := fun A B i _ hi f => by
  have : ∀ j, Mono (i.app j) := fun j => inferInstance
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (HigherCat.coherentNat.precomp i G) (SSet.yonedaEquiv.symm
        ((HigherCat.coherentNat.precomp f G).app (op ⦋0⦌) (cobar.evaluation G))) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have := coherentNat.rlp_monomorphisms_precomp i hi hG (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨cobar.transpose (SSet.yonedaEquiv sq.lift), ?_⟩
  have h := congrArg SSet.yonedaEquiv sq.fac_right
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  rw [← cobar.transpose_precomp, h, cobar.transpose_precomp, cobar.transpose_evaluation,
    Category.comp_id]

end HigherFusion
