import Canon.Lemmas.InfinityCat.LocalObjects.Filtered
import Canon.Lemmas.InfinityCat.LocalObjects.MappingSpace
import Canon.Lemmas.InfinityCat.Transport.UliftColimit

/-!
# Local objects in a larger universe

An edge is orthogonal at its source to the fat slice over `z` exactly when cocones with vertex `z`
on the rims of the prisms over it extend to the prisms.  This is a statement about maps out of
finite simplicial sets, so local objects do not change when the universe is enlarged.

## Main results

* `InfinityCat.ExtendsCocones`, `InfinityCat.isOrth_iff_extendsCocones`.
* `InfinityCat.isLocalObject_ulift_iff`: local objects in a larger universe.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A B C : SSet.{u}}

/-- Cocones with vertex `z` on the restriction of `p` along `i` extend to cocones on `p`. -/
def ExtendsCocones (i : A ⟶ B) (p : B ⟶ C) (z : C _⦋0⦌) : Prop :=
  ∀ G : A ⊗ Δ[1] ⟶ C, ι₀ ≫ G = i ≫ p → ι₁ ≫ G = SSet.const z →
    ∃ G' : B ⊗ Δ[1] ⟶ C, i ▷ Δ[1] ≫ G' = G ∧ ι₀ ≫ G' = p ∧ ι₁ ≫ G' = SSet.const z

/-- Orthogonality of an edge to a fat slice, by extensions of cocones on rims of prisms. -/
theorem isOrth_iff_extendsCocones [Quasicategory C] (e : Δ[1] ⟶ C) (z : C _⦋0⦌) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) e
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ↔
      ∀ n : ℕ, ExtendsCocones (prismRim n).ι (snd (Δ[n] : SSet.{u}) Δ[1] ≫ e) z := by
  constructor
  · intro h n G h₀ h₁
    obtain ⟨g, hg, hgf⟩ := exists_lift_of_cocone _ G h₀ h₁
    obtain ⟨g', hg'g, hg'f⟩ := h.exists_extension n g hgf
    refine ⟨g' ▷ Δ[1] ≫ altSliceOver.cocone z, ?_, ?_, ?_⟩
    · rw [← comp_whiskerRight_assoc, hg'g, hg]
    · rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hg'f]
    · rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  · intro h
    refine isOrth_of_extensions e fun n g hg => ?_
    obtain ⟨G', hG', h₀, h₁⟩ := h n (g ▷ Δ[1] ≫ altSliceOver.cocone z)
      (by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hg])
      (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const])
    obtain ⟨g', hg', hg'f⟩ := exists_lift_of_cocone _ G' h₀ h₁
    exact ⟨g', altSliceOver.hom_ext_cocone (by rw [comp_whiskerRight_assoc, hg', hG']), hg'f⟩

/-- Extending cocones does not depend on the universe. -/
theorem extendsCocones_ulift_iff {A' B' : SSet.{max u v}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (eA : uliftFunctor.{v}.obj A ≅ A') (eB : uliftFunctor.{v}.obj B ≅ B')
    (w : eA.hom ≫ i' = uliftFunctor.{v}.map i ≫ eB.hom) (p : B ⟶ C) (z : C _⦋0⦌) :
    ExtendsCocones i' (eB.inv ≫ uliftFunctor.{v}.map p) (ULift.up z) ↔ ExtendsCocones i p z := by
  have hnat : ∀ H : B ⊗ Δ[1] ⟶ C, uliftCylinder.{v} (i ▷ Δ[1] ≫ H) =
      uliftFunctor.{v}.map i ▷ Δ[1] ≫ uliftCylinder.{v} H := fun _ => rfl
  have hinj : Function.Injective (uliftCylinder.{v} : (A ⊗ Δ[1] ⟶ C) → _) := fun G G' h =>
    Ulift.fullyFaithful.{v}.map_injective ((cancel_epi (uliftCylinderIso A).inv).1 h)
  constructor
  · intro h G h₀ h₁
    obtain ⟨H', hH', H₀, H₁⟩ := h (eA.inv ▷ Δ[1] ≫ uliftCylinder.{v} G)
      (by
        rw [ι₀_comp_assoc, ι₀_uliftCylinder, h₀, Functor.map_comp, ← cancel_epi eA.hom,
          eA.hom_inv_id_assoc, reassoc_of% w, eB.hom_inv_id_assoc])
      (by
        rw [ι₁_comp_assoc, ι₁_uliftCylinder, h₁]
        rfl)
    obtain ⟨H, hH⟩ := exists_uliftCylinder_eq (eB.hom ▷ Δ[1] ≫ H')
    refine ⟨H, hinj ?_, Ulift.fullyFaithful.{v}.map_injective ?_,
      Ulift.fullyFaithful.{v}.map_injective ?_⟩
    · rw [hnat, hH, ← comp_whiskerRight_assoc, ← w, comp_whiskerRight_assoc, hH',
        ← comp_whiskerRight_assoc, eA.hom_inv_id, id_whiskerRight, Category.id_comp]
    · rw [← ι₀_uliftCylinder, hH, ι₀_comp_assoc, H₀, eB.hom_inv_id_assoc]
    · rw [← ι₁_uliftCylinder, hH, ι₁_comp_assoc, H₁]
      rfl
  · intro h G' h₀ h₁
    obtain ⟨G, hG⟩ := exists_uliftCylinder_eq (eA.hom ▷ Δ[1] ≫ G')
    obtain ⟨H, hH, H₀, H₁⟩ := h G
      (Ulift.fullyFaithful.{v}.map_injective (by
        rw [← ι₀_uliftCylinder, hG, ι₀_comp_assoc, h₀, reassoc_of% w, eB.hom_inv_id_assoc,
          Functor.map_comp]))
      (Ulift.fullyFaithful.{v}.map_injective (by
        rw [← ι₁_uliftCylinder, hG, ι₁_comp_assoc, h₁]
        rfl))
    refine ⟨eB.inv ▷ Δ[1] ≫ uliftCylinder.{v} H, ?_, ?_, ?_⟩
    · have w' : i' ≫ eB.inv = eA.inv ≫ uliftFunctor.{v}.map i := by
        rw [← cancel_epi eA.hom, eA.hom_inv_id_assoc, reassoc_of% w, eB.hom_inv_id,
          Category.comp_id]
      rw [← comp_whiskerRight_assoc, w', comp_whiskerRight_assoc, ← hnat, hH, hG,
        ← comp_whiskerRight_assoc, eA.inv_hom_id, id_whiskerRight, Category.id_comp]
    · rw [ι₀_comp_assoc, ι₀_uliftCylinder, H₀]
    · rw [ι₁_comp_assoc, ι₁_uliftCylinder, H₁]
      rfl

/-- **Local objects do not depend on the universe.** -/
theorem isLocalObject_ulift_iff [Quasicategory C] (S : Set (C _⦋1⦌)) (z : C _⦋0⦌) :
    IsLocalObject (C := uliftFunctor.{v}.obj C) (ULift.down ⁻¹' S) (ULift.up z) ↔
      IsLocalObject S z := by
  refine (isLocalObject_iff_isOrth (C := uliftFunctor.{v}.obj C) _ _).trans ?_
  rw [isLocalObject_iff_isOrth]
  have key : ∀ s : C _⦋1⦌,
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (ULift.up z) :
          (Δ[0] : SSet.{max u v}) ⟶ uliftFunctor.{v}.obj C))
        (SSet.yonedaEquiv.symm (ULift.up s))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ↔
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
        (SSet.yonedaEquiv.symm s) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
    intro s
    refine (isOrth_iff_extendsCocones _ _).trans
      ((forall_congr' fun n => ?_).trans (isOrth_iff_extendsCocones _ _).symm)
    let eB : uliftFunctor.{v}.obj (Δ[n] ⊗ Δ[1] : SSet.{u}) ≅ (Δ[n] ⊗ Δ[1] : SSet.{max u v}) :=
      Ulift.tensorIso _ _ ≪≫ whiskerRightIso (Ulift.simplexIso ⦋n⦌) _ ≪≫
        whiskerLeftIso _ (Ulift.simplexIso ⦋1⦌)
    let eA := Ulift.subcomplexIso eB (prismRim n) (prismRim n) fun _ _ => Iff.rfl
    have hp : snd (Δ[n] : SSet.{max u v}) Δ[1] ≫ SSet.yonedaEquiv.symm (ULift.up s) =
        eB.inv ≫ uliftFunctor.{v}.map (snd _ _ ≫ SSet.yonedaEquiv.symm s) := rfl
    rw [hp]
    exact extendsCocones_ulift_iff eA eB rfl _ z
  exact ⟨fun h s hs => (key s).1 (h ⟨s⟩ hs), fun h s hs => (key s.down).2 (h s.down hs)⟩

end InfinityCat
