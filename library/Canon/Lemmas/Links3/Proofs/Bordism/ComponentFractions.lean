/-
Morphisms of a localisation as fractions and as components of mapping spaces.
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.LocalisedHom
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Fractions and components of mapping spaces

Let `U` be a fully faithful functor to diagrams of Kan complexes. In the localisation at the maps
that `U` sends to levelwise weak equivalences, the morphisms from `a` to `b` are the components of
the mapping space from `U a` to the cobar construction of `U b`. A map to the cobar construction
corresponds to a left fraction, and the component of an arbitrary left fraction is determined by its
numerator and its denominator.

* `Published3.Links.ComponentFractions.homEquivComponent_symm_mk`: the fraction of a map.
* `Published3.Links.ComponentFractions.homEquivComponent_map_eq_iff`: the component of a fraction.
-/

universe v u

open CategoryTheory CobordismGeneral.Models

namespace Published3.Links.ComponentFractions

variable {A : Type u} [Category.{v} A] {J : Type} [SmallCategory J] {U : A ⥤ J ⥤ SSet.{0}}
  [U.Full] [U.Faithful] (hU : IsKanSaturated U) {a b : A}

/-- The morphism of the localisation that corresponds to a map into the cobar construction is the
left fraction of that map over the constant families. -/
theorem homEquivComponent_symm_mk
    (f : U.obj a ⟶ Canon.InjectiveReplacement.obj (U.obj b)) :
    (homEquivComponent hU a b).symm (SSet.π₀.mk (Canon.mapSpace.ofHom f)) =
      MorphismProperty.LeftFraction.map (W := diagramEquivalences U)
        ⟨U.preimage (f ≫ (replacementIso hU b).inv), toReplacement hU b, toReplacement_mem hU b⟩
        (diagramEquivalences U).Q (diagramEquivalences U).Q_inverts := by
  let φ : (diagramEquivalences U).LeftFraction a b :=
    ⟨U.preimage (f ≫ (replacementIso hU b).inv), toReplacement hU b, toReplacement_mem hU b⟩
  refine (ofComponent_mk hU f).trans ?_
  rw [ofMap, Iso.comp_inv_eq]
  exact (φ.map_comp_map_s (diagramEquivalences U).Q (diagramEquivalences U).Q_inverts).symm

/-- **Fractions.** The component of a left fraction `s⁻¹ f` is the one that postcomposition with the
denominator `s` sends to the component of the numerator `f`. -/
theorem homEquivComponent_map_eq_iff (φ : (diagramEquivalences U).LeftFraction a b)
    (x : SSet.π₀ (Canon.mapSpace (U.obj a) (Canon.InjectiveReplacement.obj (U.obj b)))) :
    homEquivComponent hU a b
        (φ.map (diagramEquivalences U).Q (diagramEquivalences U).Q_inverts) = x ↔
      SSet.mapπ₀ (Canon.mapSpace.postcomp _ (Canon.InjectiveReplacement.map (U.map φ.s))) x =
        SSet.π₀.mk (Canon.mapSpace.ofHom
          (U.map φ.f ≫ Canon.InjectiveReplacement.unit (U.obj φ.Y'))) := by
  obtain ⟨m, rfl⟩ := (homEquivComponent hU a b).surjective x
  have := (diagramEquivalences U).Q_inverts _ φ.hs
  rw [(homEquivComponent hU a b).apply_eq_iff_eq, ← toComponent_map hU φ.f]
  change _ ↔ SSet.mapπ₀ _ (toComponent hU m) = _
  rw [← toComponent_comp_map hU m φ.s]
  have h : Function.Injective (toComponent hU (a := a) (b := φ.Y')) :=
    (homEquivComponent hU a φ.Y').injective
  rw [h.eq_iff, ← φ.map_comp_map_s _ (diagramEquivalences U).Q_inverts, cancel_mono, eq_comm]

end Published3.Links.ComponentFractions
