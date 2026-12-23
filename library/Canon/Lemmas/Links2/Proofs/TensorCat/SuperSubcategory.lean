import Canon.Lemmas.TensorCat.WittGroup.SubcategoryClass
import Canon.Published2.SSubcategory.Category

/-!
# Subcategories over super vector spaces

Let the Müger centre of a braided fusion category be the image of the super vector spaces.  The
proofs on the super Witt group use the fusion subcategories that contain this image and meet their
centralizer only there.  These are the official slightly degenerate s-subcategories, and both sides
make the same category over super vector spaces of them.

## Main results

* `isSuperSubcategory_iff`: the two notions of a subcategory agree.
* `superSubcategory_obj_eq`: they become the same category over super vector spaces.
-/

open CategoryTheory TensorCat TensorCat.SuperSubcategory

universe v

namespace Published2.Links.TensorCat

variable {k : Type v} [Field k] {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] [IsFusion k D] {e : (SuperVec k).1 ⥤ D} [e.Braided]
  [e.Additive] [e.Linear k] {M : ObjectProperty D}

/-- Let the Müger centre of the braided fusion category `D` be the image of the super vector spaces
under `e`.  A class `M` of objects of `D` is a subcategory over super vector spaces in the sense of
the proofs exactly if it is an official slightly degenerate s-subcategory. -/
theorem isSuperSubcategory_iff (he : e.essImage = mugerCenter D) :
    IsSuperSubcategory e M ↔ SSubcategory.IsSlightlyDegenerate k e M := by
  refine ⟨fun h => ⟨(isFusionSubcategory_iff_isThickMonoidal k M).2 h.isThickMonoidal,
    le_antisymm h.inf_centralizer_le (le_inf h.le fun X hX Y _ =>
      (mugerCenter_iff D).1 (he ▸ hX) Y)⟩, fun h => ⟨?_, ?_, h.inf_centralizer_eq.le⟩⟩
  · exact (isFusionSubcategory_iff_isThickMonoidal k M).1 h.isFusionSubcategory
  · exact h.inf_centralizer_eq.ge.trans inf_le_left

/-- For such a subcategory `M` the proofs and the official library take the same braided fusion
category over super vector spaces. -/
theorem superSubcategory_obj_eq [IsAlgClosed k] [CharZero k] [e.Full] [e.Faithful]
    (he : e.essImage = mugerCenter D) (hM : IsSuperSubcategory e M) :
    obj he hM = ((isSuperSubcategory_iff he).1 hM).category :=
  rfl

end Published2.Links.TensorCat
