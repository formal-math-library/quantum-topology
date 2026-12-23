/-
Comparisons of images that respect tensor products, and comparisons of marked images.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Homomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear

/-!
# Comparisons of images and tensor products

A comparison of the images of two monoidal homomorphisms respects tensor products if it carries the
transported tensor product of two 2-morphisms to that of their images. If the values of the
homomorphisms carry marks, then the comparison is one of marked images.

## Main definitions

* `FurtherProofs.EmergentFermions.ImageComparison.IsMonoidal`: tensor products are respected.
* `FurtherProofs.EmergentFermions.ImageComparison.restrict`: the comparison of marked images.
-/

universe x x' w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Pseudofunctor.StrongTrans HigherFusion
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions.ImageComparison

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
  {MD : MonoidalBicategory D} {H : MonoidalHomomorphism MA MM} {K : MonoidalHomomorphism MA MD}
  (β : ImageComparison H.toPseudofunctor K.toPseudofunctor)

/-- A comparison of images **respects tensor products** if it carries the tensor product of two
2-morphisms between images, transported to images, to that of their images. -/
def IsMonoidal : Prop :=
  ∀ {a b a' b' : A} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {φ : H.map f ⟶ H.map g}
    {ψ : H.map f' ⟶ H.map g'} {ζ : H.map (MA.tensorHom f f') ⟶ H.map (MA.tensorHom g g')},
    LegsComm (tensorComparisonNat H.χ.hom f f') (tensorComparisonNat H.χ.hom g g')
      (MM.tensorHom₂ φ ψ) ζ →
    LegsComm (tensorComparisonNat K.χ.hom f f') (tensorComparisonNat K.χ.hom g g')
      (MD.tensorHom₂ (β.equiv f g φ) (β.equiv f' g' ψ)) (β.equiv _ _ ζ)

variable {R : Restriction.{x} MM} {R' : Restriction.{x'} MD} {m : ∀ z, R.Mark (H.obj z)}
  {m' : ∀ z, R'.Mark (K.obj z)} (hm : R.MonoidalLifts H m) (hm' : R'.MonoidalLifts K m')

/-- A comparison of images is one of marked images. -/
def restrict :
    ImageComparison hm.homomorphism.toPseudofunctor hm'.homomorphism.toPseudofunctor where
  equiv f g := (Restriction.cellEquiv _ _).trans ((β.equiv f g).trans
    (Restriction.cellEquiv (hm'.pseudofunctor.map f) (hm'.pseudofunctor.map g)).symm)
  map₂ η := Restriction.Cell.ext (β.map₂ η)
  comp _ _ := Restriction.Cell.ext (β.comp _ _)
  whiskerLeft x _ _ _ := Restriction.Cell.ext (β.whiskerLeft x _)
  whiskerRight _ x := Restriction.Cell.ext (β.whiskerRight _ x)

variable {β}

theorem IsMonoidal.restrict (h : β.IsMonoidal) : (β.restrict hm hm').IsMonoidal :=
  fun h' => Restriction.Cell.ext (h (congrArg Restriction.Cell.val h'))

end FurtherProofs.EmergentFermions.ImageComparison

end
