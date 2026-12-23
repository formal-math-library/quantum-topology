import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite

/-!
# The slice over an object in a larger universe

The fat slice over a lifted object is the lift of the fat slice.

## Main results

* `InfinityCat.altSliceOver.ofUlift`, `InfinityCat.altSliceOver.isIso_ofUlift`: the comparison is an
  isomorphism.
* `InfinityCat.altSliceOver.ofUlift_forget`: it lies over the base.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.altSliceOver

variable {C : SSet.{u}} (X : C _⦋0⦌)

/-- An object in a larger universe. -/
abbrev upVertex : (Δ[0] : SSet.{max u v}) ⟶ uliftFunctor.{v}.obj C :=
  SSet.yonedaEquiv.symm (ULift.up X : (uliftFunctor.{v}.obj C) _⦋0⦌)

/-- The lift of the cocone of a slice ends at the lifted object. -/
theorem ι₁_uliftCylinder_cocone : ι₁ ≫ uliftCylinder.{v} (cocone X) =
    SSet.const (ULift.up X : (uliftFunctor.{v}.obj C) _⦋0⦌) := by
  rw [ι₁_uliftCylinder, ι₁_cocone]
  rfl

/-- The lift of the fat slice over an object, in the fat slice over the lift of the object. -/
def ofUlift : uliftFunctor.{v}.obj (altSliceOver (SSet.yonedaEquiv.symm X)) ⟶
    altSliceOver (upVertex.{v} X) :=
  ofCocone (uliftCylinder.{v} (cocone X)) (ι₁_uliftCylinder_cocone X)

/-- The cocone of the comparison is the lift of the cocone. -/
theorem ofUlift_cocone : ofUlift.{v} X ▷ Δ[1] ≫ cocone (W := uliftFunctor.{v}.obj C) (ULift.up X) =
    uliftCylinder.{v} (cocone X) :=
  ofCocone_cocone _ _

/-- The comparison lies over the base. -/
theorem ofUlift_forget : ofUlift.{v} X ≫ forget _ = uliftFunctor.{v}.map (forget _) := by
  have h := congrArg (ι₀ ≫ ·) (ofUlift_cocone.{v} X)
  simp only [ι₀_comp_assoc, ι₀_cocone, ι₀_uliftCylinder] at h
  exact h

/-- Maps to the slice, lifted to a larger universe, have the lifted cocones. -/
theorem map_ofUlift_cocone {M : SSet.{u}} (f : M ⟶ altSliceOver (SSet.yonedaEquiv.symm X)) :
    (uliftFunctor.{v}.map f ≫ ofUlift.{v} X) ▷ Δ[1] ≫
        cocone (W := uliftFunctor.{v}.obj C) (ULift.up X) =
      uliftCylinder.{v} (f ▷ Δ[1] ≫ cocone X) := by
  rw [comp_whiskerRight_assoc, ofUlift_cocone, uliftCylinder, uliftCylinder, Functor.map_comp]
  rfl

/-- The fat slice over a lifted object is the lift of the fat slice. -/
theorem isIso_ofUlift : IsIso (ofUlift.{v} X) := by
  have key {n : SimplexCategory} (f : stdSimplex.obj n ⟶ altSliceOver (SSet.yonedaEquiv.symm X)) :
      (ofUlift.{v} X).app (op n) ⟨SSet.yonedaEquiv f⟩ =
        SSet.yonedaEquiv ((Ulift.simplexIso n).inv ≫ uliftFunctor.{v}.map f ≫ ofUlift.{v} X) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, Ulift.yonedaEquiv_simplexIso_inv_map]
  have : ∀ m, IsIso ((ofUlift.{v} X).app m) := fun ⟨n⟩ => by
    refine (isIso_iff_bijective _).2 ⟨?_, fun t => ?_⟩
    · rintro ⟨s⟩ ⟨t⟩ h
      obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.surjective s
      obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.surjective t
      have h' := (cancel_epi _).1
        (SSet.yonedaEquiv.injective ((key f).symm.trans (h.trans (key g))))
      have h'' := congrArg (fun k => k ▷ Δ[1] ≫ cocone (W := uliftFunctor.{v}.obj C) _) h'
      simp only [map_ofUlift_cocone] at h''
      rw [hom_ext_cocone (Ulift.fullyFaithful.{v}.map_injective ((cancel_epi _).1 h''))]
    · obtain ⟨T, rfl⟩ := SSet.yonedaEquiv.surjective t
      obtain ⟨c, hc⟩ := exists_uliftCylinder_eq (((Ulift.simplexIso n).hom ≫ T) ▷ Δ[1] ≫ cocone _)
      have hc₁ : ι₁ ≫ c = SSet.const X := Ulift.fullyFaithful.{v}.map_injective (by
        refine (ι₁_uliftCylinder c).symm.trans ((congrArg (ι₁ ≫ ·) hc).trans ?_)
        refine (ι₁_comp_assoc _ _).trans ?_
        exact (congrArg (_ ≫ ·) (ι₁_cocone _)).trans (comp_const _ _))
      refine ⟨⟨SSet.yonedaEquiv (ofCocone c hc₁)⟩, (key _).trans (congrArg _ ?_)⟩
      rw [Iso.inv_comp_eq]
      refine hom_ext_cocone ?_
      rw [map_ofUlift_cocone, ofCocone_cocone, hc]
  exact NatIso.isIso_of_isIso_app _

end InfinityCat.altSliceOver
