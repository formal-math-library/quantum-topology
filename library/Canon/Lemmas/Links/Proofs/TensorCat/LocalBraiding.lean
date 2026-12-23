import Canon.Lemmas.TensorCat.RightModule.LocalBraiding
import Canon.Published.LocalModule.MonoidalInclusion

/-!
# The braiding of local modules

Let `A` be a commutative algebra in a braided monoidal category. A local module over `A` can be
taken as an object of the category `TensorCat.LocalMod A`, whose braiding is a part of
`TensorCat.LocalMod.braidedMonoidal A`, or as a right module that satisfies the condition of
locality, with the braiding `TensorCat.RightMod.localBraidingIso`. The inclusion of the local
modules into the right modules carries one braiding to the other.

## Main results

* `Published.Links.LocalBraiding.localBraidingIso_eq`: the two braidings of two local right modules
  are equal.
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat Published.LocalModule

namespace Published.Links.LocalBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- For two right modules `M` and `N` that are local, `TensorCat.RightMod.localBraidingIso` is the
braiding `M ⊗_A N ≅ N ⊗_A M` of the braided monoidal category
`TensorCat.LocalMod.braidedMonoidal A` of local modules. The tensor products in the two categories
are identified by the strict monoidal structure of the inclusion. -/
theorem localBraidingIso_eq {M N : RightMod A} (hM : RightMod.isLocal A M)
    (hN : RightMod.isLocal A N) :
    RightMod.localBraidingIso hM hN =
      (inclusionMonoidal A).μIso (.ofRightMod M hM) (.ofRightMod N hN) ≪≫
        (inclusion A).mapIso ((LocalMod.braidedMonoidal A).2.braiding (.ofRightMod M hM)
          (.ofRightMod N hN)) ≪≫
        ((inclusionMonoidal A).μIso (.ofRightMod N hN) (.ofRightMod M hM)).symm :=
  Iso.ext (RightMod.hom_ext ((Category.id_comp _).trans (Category.comp_id _)).symm)

end Published.Links.LocalBraiding
