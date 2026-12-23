/-
The relations between the generators of the open-closed cobordism category.
-/
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# The relations between the generators of `2Cob^ext`

The surfaces glued from the ten generators satisfy the laws of a knowledgeable Frobenius algebra
(Lauda and Pfeiffer, Proposition 3.10).

## Main results

* `Published3.OpenClosed.one_pants`, …, `Published3.OpenClosed.pants_copants'`: the circle is a
  commutative Frobenius object.
* `Published3.OpenClosed.one_merge`, …, `Published3.OpenClosed.merge_split'`: the interval is a
  symmetric Frobenius object.
* `Published3.OpenClosed.disc_zipper`, `pants_zipper`, `zipper_merge`, `cozipper_adjoint`,
  `split_merge`: the zipper and the cozipper join them to a knowledgeable Frobenius object.
-/

noncomputable section

namespace Published3.OpenClosed

open CategoryTheory MonoidalCategory OpenClosedWord

/-! ### The circle -/

theorem one_pants : discHom ▷ circle ≫ pantsHom = (λ_ circle).hom :=
  planarGenerators.one_mulC

theorem pants_one : circle ◁ discHom ≫ pantsHom = (ρ_ circle).hom :=
  planarGenerators.mul_oneC

theorem pants_assoc :
    pantsHom ▷ circle ≫ pantsHom = (α_ _ _ _).hom ≫ circle ◁ pantsHom ≫ pantsHom :=
  planarGenerators.mul_assocC

theorem counit_copants : copantsHom ≫ capHom ▷ circle = (λ_ circle).inv :=
  planarGenerators.counit_comulC

theorem copants_counit : copantsHom ≫ circle ◁ capHom = (ρ_ circle).inv :=
  planarGenerators.comul_counitC

theorem copants_assoc :
    copantsHom ≫ circle ◁ copantsHom = copantsHom ≫ copantsHom ▷ circle ≫ (α_ _ _ _).hom :=
  planarGenerators.comul_assocC

theorem pants_copants :
    pantsHom ≫ copantsHom = copantsHom ▷ circle ≫ (α_ _ _ _).hom ≫ circle ◁ pantsHom :=
  planarGenerators.mul_comulC

theorem pants_copants' :
    pantsHom ≫ copantsHom = circle ◁ copantsHom ≫ (α_ _ _ _).inv ≫ pantsHom ▷ circle :=
  planarGenerators.mul_comulC'

theorem pants_comm : (β_ circle circle).hom ≫ pantsHom = pantsHom :=
  planarGenerators.mul_commC

/-! ### The interval -/

theorem one_merge : halfDiscHom ▷ interval ≫ mergeHom = (λ_ interval).hom :=
  planarGenerators.one_mulA

theorem merge_one : interval ◁ halfDiscHom ≫ mergeHom = (ρ_ interval).hom :=
  planarGenerators.mul_oneA

theorem merge_assoc :
    mergeHom ▷ interval ≫ mergeHom = (α_ _ _ _).hom ≫ interval ◁ mergeHom ≫ mergeHom :=
  planarGenerators.mul_assocA

theorem counit_split : splitHom ≫ halfDiscCapHom ▷ interval = (λ_ interval).inv :=
  planarGenerators.counit_comulA

theorem split_counit : splitHom ≫ interval ◁ halfDiscCapHom = (ρ_ interval).inv :=
  planarGenerators.comul_counitA

theorem split_assoc :
    splitHom ≫ interval ◁ splitHom = splitHom ≫ splitHom ▷ interval ≫ (α_ _ _ _).hom :=
  planarGenerators.comul_assocA

theorem merge_split :
    mergeHom ≫ splitHom = splitHom ▷ interval ≫ (α_ _ _ _).hom ≫ interval ◁ mergeHom :=
  planarGenerators.mul_comulA

theorem merge_split' :
    mergeHom ≫ splitHom = interval ◁ splitHom ≫ (α_ _ _ _).inv ≫ mergeHom ▷ interval :=
  planarGenerators.mul_comulA'

theorem merge_symm :
    (β_ interval interval).hom ≫ mergeHom ≫ halfDiscCapHom = mergeHom ≫ halfDiscCapHom :=
  planarGenerators.braiding_mul_counitA

/-! ### The zipper and the cozipper -/

theorem disc_zipper : discHom ≫ zipperHom = halfDiscHom :=
  planarGenerators.one_ι

theorem pants_zipper : pantsHom ≫ zipperHom = (zipperHom ⊗ₘ zipperHom) ≫ mergeHom :=
  planarGenerators.mul_ι

theorem zipper_merge :
    zipperHom ▷ interval ≫ mergeHom =
      zipperHom ▷ interval ≫ (β_ interval interval).hom ≫ mergeHom :=
  planarGenerators.knowledge

theorem cozipper_adjoint :
    circle ◁ cozipperHom ≫ pantsHom ≫ capHom = zipperHom ▷ interval ≫ mergeHom ≫ halfDiscCapHom :=
  planarGenerators.duality

theorem split_merge :
    splitHom ≫ (β_ interval interval).hom ≫ mergeHom = cozipperHom ≫ zipperHom :=
  planarGenerators.cardy

end Published3.OpenClosed

end
