/-
The tensor product of gluing data is the one of their homomorphism to the Brauer–Picard 2-group.
-/
import Canon.Lemmas.Links2.Proofs.GradedExtension.TwoGroupHom
import Canon.Lemmas.TensorCat.GradedExtension.GlueTensor
import Canon.Published2.TwoGroupHom.GluedAssociator

/-!
# The tensor product of gluing data

Gluing data `Γ` define a homomorphism from `G` to the Brauer–Picard 2-group of `C`.  The category
`TensorCat.GluingData.Total` glued from `Γ`, with its tensor product and its associator, is the one
that `Published2.TwoGroupHom.Glued` glues from this homomorphism.

* `Published2.Links.GluedTensor.totalEquivalence`: the equivalence of the two categories.
* `Published2.Links.GluedTensor.map_tensorHom`: it carries the tensor product to the tensor product.
* `Published2.Links.GluedTensor.map_assocIso`: it carries the associator to the associator.
-/

noncomputable section

universe w

open CategoryTheory TensorCat Published2.TwoGroupHom Published2.Links.TwoGroupHom

open scoped CategoryTheory.Prod

namespace Published2.Links.GluedTensor

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C} (Γ : GluingData M)

/-- The category of gluing data, `TensorCat.GluingData.Total`, is equivalent to the category glued
from their homomorphism to the Brauer–Picard 2-group, `Published2.TwoGroupHom.Glued`: a family of
objects is sent to itself, and so is a family of morphisms. -/
def totalEquivalence : Γ.Total ≌ (ofGluingData Γ).Glued where
  functor := { obj X := X.obj, map f := f }
  inverse := { obj X := ⟨X⟩, map f := f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.comp_id (𝟙 (X.obj : (ofGluingData Γ).Glued))

/-- The product of objects of two degrees, `TensorCat.GluingData.box`, is the product of the
homomorphism. -/
theorem box_eq {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    Γ.box p x y = ((Glued.box (F := ofGluingData Γ) p).obj x).obj y :=
  rfl

variable [Finite G] {Γ}

/-- The tensor product of two families, `TensorCat.GluingData.tensorObj`, is their tensor product in
the glued category. -/
theorem obj_tensorObj (X Y : Γ.Total) :
    (totalEquivalence Γ).functor.obj (Γ.tensorObj X Y) =
      (Glued.tensor (ofGluingData Γ)).obj (X.obj, Y.obj) :=
  rfl

/-- The tensor product of two morphisms, `TensorCat.GluingData.tensorHom`, is their tensor product
in the glued category. -/
theorem map_tensorHom {X X' Y Y' : Γ.Total} (f : X ⟶ X') (f' : Y ⟶ Y') :
    (totalEquivalence Γ).functor.map (Γ.tensorHom f f') =
      (Glued.tensor (ofGluingData Γ)).map
        ((totalEquivalence Γ).functor.map f ×ₘ (totalEquivalence Γ).functor.map f') :=
  rfl

/-- The associator of gluing data, `TensorCat.GluingData.assocIso`, is the associator of the glued
category. -/
theorem map_assocIso (X Y Z : Γ.Total) :
    (totalEquivalence Γ).functor.mapIso (Γ.assocIso X Y Z) =
      Glued.associator (F := ofGluingData Γ) X.obj Y.obj Z.obj := by
  refine Iso.ext (funext fun m => ?_)
  refine GluingData.inclLeft_hom_ext fun {g h gh l} p p' => ?_
  have q' : g * (h * l) = m := by rw [← mul_assoc, p, p']
  refine (GluingData.inclLeft_assocApp X Y Z p rfl p' q').trans ?_
  rw [GluingData.inclRight, GluingData.inclLeft, GluingData.boxMap_id_left,
    GluingData.boxMap_id_right]
  exact (Glued.ι_associator (F := ofGluingData Γ) X.obj Y.obj Z.obj p rfl p' q').symm.trans
    (Category.assoc _ _ _).symm

end Published2.Links.GluedTensor

end
