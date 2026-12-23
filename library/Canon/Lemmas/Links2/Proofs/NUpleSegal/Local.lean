import Canon.Lemmas.Links2.NUpleSegal.SegalMaps
import Canon.Lemmas.Links2.NUpleSegal.StrictMaps
import Canon.Lemmas.Links2.Proofs.HigherCat.NFoldSegal
import Canon.Lemmas.Links2.Proofs.HigherCat.StrictTransformation
import Canon.Published2.NUpleSegal
import Canon.TangleGeneral.Local.Proofs.Basic

/-!
# Local maps and Segal equivalences

The proofs call a map of diagrams of simplicial sets in `N` simplicial directions local when every
injectively fibrant `N`-uple Segal space sees it as a weak equivalence of the simplicial sets of
maps. Officially these maps are the Segal equivalences, which are tested on the spaces of homotopy
coherent natural transformations. The targets and the maps are the same.

## Main results

* `Published2.Links.NUpleSegal.isTarget_iff`: the targets are the fibrant `N`-uple Segal spaces.
* `Published2.Links.NUpleSegal.isLocal_iff`: the local maps are the Segal equivalences.
-/

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.SimplicialPresheaf (injectiveFibrations mappingSpacePrecomp)
open Published2.Links.StrictTransformation (mapSpaceIso component toStrict_π)
open TangleGeneral.Local (Diagram IsTarget IsLocal)

namespace Published2.Links.NUpleSegal

variable {J : Type} [SmallCategory J]

/-- A diagram is injectively fibrant in the sense of the proofs exactly if its map to the terminal
diagram is a fibration of the injective model structure. -/
theorem isInjectivelyFibrant_iff {X : J ⥤ SSet.{0}} :
    Canon.IsInjectivelyFibrant X ↔ injectiveFibrations J (terminal.from X) := by
  refine ⟨fun h A B i hi => ⟨fun {u v} _ => ?_⟩, fun h A B i _ hw u => ?_⟩
  · have : ∀ j, Mono (i.app j) := hi.1
    obtain ⟨w, hw⟩ := h i (NatTrans.mono_of_mono_app i)
      (fun j => (HigherCat.Bridge.isWeakEquivalence_iff _).2
        ((SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1 (hi.2 j))) u
    exact ⟨⟨{ l := w, fac_left := hw, fac_right := terminal.hom_ext _ _ }⟩⟩
  · have := h i ⟨fun _ => inferInstance, fun j =>
      (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2
        ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hw j))⟩
    have sq : CommSq u i (terminal.from X) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩

/-- Restriction along a map is the same for the simplicial sets of maps of the proofs and for the
official simplicial sets of strict transformations. -/
theorem precomp_comp_mapSpaceIso {F F' : J ⥤ SSet.{0}} (α : F ⟶ F') (Z : J ⥤ SSet.{0}) :
    Canon.mapSpace.precomp α Z ≫ (mapSpaceIso F Z).hom =
      (mapSpaceIso F' Z).hom ≫ mappingSpacePrecomp α Z := by
  refine end_.hom_ext fun d => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (Canon.mapSpace.precomp α Z ≫ ·)
    (toStrict_π F Z d)).trans ?_)
  refine Eq.trans ?_ ((congrArg (_ ≫ ·)
    (SSet.MappingSpace.mappingSpacePrecomp_π α Z d)).symm.trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ ((congrArg (· ≫ _) (toStrict_π F' Z d)).symm.trans (Category.assoc _ _ _))
  refine (SimplicialPresheaf.homObjEquiv _ _ _).injective ?_
  rw [SimplicialPresheaf.homObjEquiv_whiskerRight]
  rfl

variable {N : ℕ}

/-- **Fibrant Segal spaces in several directions.** The targets of the proofs are the official
fibrant `N`-uple Segal spaces. -/
theorem isTarget_iff {Z : Diagram N} : IsTarget Z ↔ Published2.NUpleSegal.IsFibrantSegal Z := by
  refine ⟨fun h => ⟨isInjectivelyFibrant_iff.1 h.fibrant, fun i k =>
    HigherCat.isSegalSpace_iff.1 (h.segal.isSegal i k)⟩, fun h => ⟨isInjectivelyFibrant_iff.2 h.1,
      Published2.NUpleSegal.kanComplex_of_injectiveFibrations h.1, fun i k =>
        HigherCat.isSegalSpace_iff.2 (h.2 i k)⟩⟩

/-- **Local maps.** A map of diagrams of simplicial sets in `N` directions is local in the sense of
the proofs exactly if it is a Segal equivalence. -/
theorem isLocal_iff {X Y : Diagram N} {α : X ⟶ Y} :
    IsLocal α ↔ Published2.NUpleSegal.IsSegalEquivalence α := by
  refine forall_congr' fun Z => ?_
  rw [isTarget_iff]
  refine forall_congr' fun hZ => ?_
  rw [HigherCat.Bridge.isWeakEquivalence_iff,
    Published2.NUpleSegal.isWeakEquivalence_precomp_iff _ hZ.1]
  have hi : ∀ A : Diagram N, HigherCat.IsWeakEquivalence (mapSpaceIso A Z).hom := fun A =>
    HigherCat.isWeakEquivalence_of_isIso _
  have e := precomp_comp_mapSpaceIso α Z
  exact ⟨fun h => .of_comp_left (hi Y) (e ▸ h.comp (hi X)),
    fun h => .of_comp_right (hi X) (e ▸ (hi Y).comp h)⟩

end Published2.Links.NUpleSegal
