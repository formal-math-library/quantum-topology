import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.LocalOver
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Locality of a base change

The maps over `B'` into the base change of a simplicial set over `B` along `r : B' ⟶ B` are the
maps over `B` into it, so the base change is local along a map exactly when the simplicial set is
local along its composite with `r`.

## Main results

* `SSet.IsLocalOver.iff_of_isPullback`, `SSet.IsLocalOver.pullback_iff`.
-/

universe u

open CategoryTheory Limits InfinityCat

noncomputable section

namespace SSet.IsLocalOver

/-- The base change in a pullback square is local along a map exactly when the original is along
the composite. -/
theorem iff_of_isPullback {B B' X Y : SSet.{u}} {V : Over B} {V' : Over B'} {t : V'.left ⟶ V.left}
    {r : B' ⟶ B} (sq : IsPullback t V'.hom V.hom r) (f : X ⟶ Y) (w : Y ⟶ B') :
    IsLocalOver V' f w ↔ IsLocalOver V f (w ≫ r) := by
  have e := mapOverIsoOfIsPullback_precomp sq f (rfl : f ≫ w = f ≫ w)
  rw [iff_of_eq (Category.assoc f w r).symm, IsLocalOver,
    isLocalAlong_iff_isEquivalence_precomp, isLocalAlong_iff_isEquivalence_precomp]
  constructor <;> intro h
  · have h' := h.iso_comp_iso (mapOverIsoOfIsPullback sq w).symm
      (mapOverIsoOfIsPullback sq (f ≫ w))
    simp only [Iso.symm_hom] at h'
    erw [e, Iso.inv_hom_id_assoc] at h'
    exact h'
  · have h' := h.iso_comp_iso (mapOverIsoOfIsPullback sq w)
      (mapOverIsoOfIsPullback sq (f ≫ w)).symm
    simp only [Iso.symm_hom] at h'
    erw [← reassoc_of% e, Iso.hom_inv_id, Category.comp_id] at h'
    exact h'

/-- A base change is local along a map exactly when the original is along the composite. -/
theorem pullback_iff {B B' X Y : SSet.{u}} {V : Over B} (r : B' ⟶ B) (f : X ⟶ Y) (w : Y ⟶ B') :
    IsLocalOver (Over.mk (pullback.snd V.hom r)) f w ↔ IsLocalOver V f (w ≫ r) :=
  iff_of_isPullback (V' := Over.mk (pullback.snd V.hom r)) (IsPullback.of_hasPullback V.hom r) f w

end SSet.IsLocalOver
