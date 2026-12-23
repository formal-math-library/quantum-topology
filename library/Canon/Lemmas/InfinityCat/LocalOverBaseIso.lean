import Canon.Lemmas.InfinityCat.LocalOver

/-!
# Locality does not depend on the names of the base and of the target

Isomorphisms of the base and of the target carry the spaces of maps over one base to those over
the other, so they preserve locality.

## Main results

* `SSet.IsLocalOver.of_isIso_base`.
-/

universe u

open CategoryTheory InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.mapOver

variable {S X X' B B' : SSet.{u}}

/-- Maps over a base, as maps over an isomorphic base into an isomorphic target. -/
def baseIso (w : S ⟶ B) {q : X ⟶ B} {q' : X' ⟶ B'} (α : B ⟶ B') [Mono α] (i : X ≅ X')
    (hi : i.hom ≫ q' = q ≫ α) : mapOver w q ≅ mapOver (w ≫ α) q' :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun h ↦ ⟨h.1 ≫ i.hom, by rw [Category.assoc, hi, ← Category.assoc, h.2,
        Category.assoc]⟩
      invFun := fun h ↦ ⟨h.1 ≫ i.inv, (cancel_mono α).1 (by
        rw [Category.assoc, Category.assoc, ← hi, Iso.inv_hom_id_assoc, h.2, Category.assoc])⟩
      left_inv := fun h ↦ Subtype.ext (by simp)
      right_inv := fun h ↦ Subtype.ext (by simp) })
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Category.assoc _ _ _)

/-- The identification commutes with restriction. -/
theorem precomp_baseIso {S' : SSet.{u}} (f : S' ⟶ S) (w : S ⟶ B) {q : X ⟶ B} {q' : X' ⟶ B'}
    (α : B ⟶ B') [Mono α] (i : X ≅ X') (hi : i.hom ≫ q' = q ≫ α) :
    precomp f rfl q ≫ (baseIso (f ≫ w) α i hi).hom =
      (baseIso w α i hi).hom ≫ precomp f (Category.assoc f w α).symm q' :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Category.assoc _ _ _)

end InfinityCat.mapOver

namespace SSet.IsLocalOver

/-- Locality is carried along isomorphisms of the base and of the target. -/
theorem of_isIso_base {B B' X Y : SSet.{u}} {W : Over B} {W' : Over B'} (α : B ⟶ B') [IsIso α]
    (i : W.left ≅ W'.left) (hi : i.hom ≫ W'.hom = W.hom ≫ α) {f : X ⟶ Y} {w : Y ⟶ B}
    (h : IsLocalOver W f w) : IsLocalOver W' f (w ≫ α) := by
  refine (iff_of_eq (Category.assoc f w α).symm).2
    ((isLocalAlong_iff_isEquivalence_precomp _ _).2 ?_)
  have e := ((isLocalAlong_iff_isEquivalence_precomp _ _).1 h).iso_comp_iso
    (mapOver.baseIso w α i hi).symm (mapOver.baseIso (f ≫ w) α i hi)
  change IsEquivalence (_ ≫ mapOver.precomp f rfl W.hom ≫ _) at e
  rw [Iso.symm_hom] at e
  erw [mapOver.precomp_baseIso f w α i hi, Iso.inv_hom_id_assoc] at e
  exact e

end SSet.IsLocalOver
