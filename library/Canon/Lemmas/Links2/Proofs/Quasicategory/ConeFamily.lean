/-
Families of cones over a diagram: the notion of the proofs and the official fat slice.
-/
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeRestriction

/-!
# Families of cones and the fat slice over a diagram

A simplex of `SSet.coneFamily a` is a simplex of `X` with a family of cylinders on `W` over it that
starts at the constant map and ends at the diagram `a : W ⟶ X`.  A simplex of the official fat slice
`InfinityCat.altSliceOver a` is a map out of a cylinder with the same ends, in which the parameter
stands in front.  The two simplicial sets are isomorphic over `X`.

## Main results

* `Published2.Links.Quasicategory.coneFamilyIso`: the isomorphism, for every diagram.
* `Published2.Links.Quasicategory.coneFamilyIso_hom_forget`: it is one over `X`.
* `Published2.Links.Quasicategory.coneFamilyIso_hom_eval`: it carries the tautological cylinder of
  one to that of the other.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial
open CartesianMonoidalCategory (fst snd)
open SSet (coneFamily)
open InfinityCat (altSliceOver)

namespace Published2.Links.Quasicategory

variable {W X : SSet.{u}} (a : W ⟶ X)

/-- A family of cones over a diagram, as a simplex of the official fat slice over it. -/
noncomputable def coneFamilyToSlice : (coneFamily a : SSet.{u}) ⟶ altSliceOver a :=
  altSliceOver.lift (coneFamily.unshuffle _ W ≫ coneFamily.cylinder (𝟙 _)) (coneFamily.point (𝟙 _))
    (coneFamily.ι₀_unshuffle (coneFamily.ι₀_cylinder _))
    (coneFamily.ι₁_unshuffle (coneFamily.ι₁_cylinder _))

/-- A simplex of the official fat slice over a diagram, as a family of cones over it. -/
noncomputable def sliceToConeFamily : altSliceOver a ⟶ (coneFamily a : SSet.{u}) :=
  coneFamily.liftHom a (altSliceOver.forget a) (coneFamily.shuffle _ W ≫ altSliceOver.eval a)
    (coneFamily.ι₀_shuffle (altSliceOver.ι₀_eval a)) (coneFamily.ι₁_shuffle (altSliceOver.ι₁_eval a))

/-- The cylinder of the map from the families of cones to the fat slice. -/
theorem coneFamilyToSlice_eval : (coneFamilyToSlice a ▷ W ▷ Δ[1]) ≫ altSliceOver.eval a =
    coneFamily.unshuffle _ W ≫ coneFamily.cylinder (𝟙 _) :=
  altSliceOver.lift_eval _ _ _ _

/-- The map from the families of cones to the fat slice lies over `X`. -/
theorem coneFamilyToSlice_forget :
    coneFamilyToSlice a ≫ altSliceOver.forget a = (coneFamily a).ι ≫ fst _ _ :=
  (altSliceOver.lift_forget _ _ _ _).trans (Category.id_comp _)

/-- The families of cones over a diagram are the simplices of the official fat slice over it: the
two simplicial sets are isomorphic, for every diagram. -/
noncomputable def coneFamilyIso : (coneFamily a : SSet.{u}) ≅ altSliceOver a where
  hom := coneFamilyToSlice a
  inv := sliceToConeFamily a
  hom_inv_id := by
    refine coneFamily.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans
        ((congrArg (coneFamilyToSlice a ≫ ·) (coneFamily.point_liftHom _ _ _ _)).trans ?_)
      exact (coneFamilyToSlice_forget a).trans (Category.id_comp _).symm
    · rw [coneFamily.cylinder_comp, sliceToConeFamily, coneFamily.cylinder_liftHom]
      refine Eq.trans ?_ (coneFamily.shuffle_unshuffle_assoc (coneFamily.cylinder (𝟙 _)))
      rw [← coneFamilyToSlice_eval]
      exact SSet.hom_ext fun _ ↦ rfl
  inv_hom_id := by
    refine altSliceOver.hom_ext ?_ ?_
    · rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, coneFamilyToSlice_eval]
      have h := coneFamily.cylinder_comp (sliceToConeFamily a) (𝟙 _)
      rw [Category.comp_id, sliceToConeFamily, coneFamily.cylinder_liftHom] at h
      refine Eq.trans ?_ ((congrArg (coneFamily.unshuffle _ W ≫ ·) h.symm).trans ?_)
      · exact SSet.hom_ext fun _ ↦ rfl
      · exact SSet.hom_ext fun _ ↦ rfl
    · rw [Category.assoc, coneFamilyToSlice_forget, Category.id_comp]
      exact coneFamily.point_liftHom _ _ _ _

/-- The isomorphism of the families of cones with the fat slice is one over `X`. -/
theorem coneFamilyIso_hom_forget :
    (coneFamilyIso a).hom ≫ altSliceOver.forget a = (coneFamily a).ι ≫ fst _ _ :=
  coneFamilyToSlice_forget a

/-- The isomorphism of the families of cones with the fat slice carries the tautological cylinder of
one to that of the other. -/
theorem coneFamilyIso_hom_eval : ((coneFamilyIso a).hom ▷ W ▷ Δ[1]) ≫ altSliceOver.eval a =
    coneFamily.unshuffle _ W ≫ coneFamily.cylinder (𝟙 _) :=
  coneFamilyToSlice_eval a

end Published2.Links.Quasicategory
