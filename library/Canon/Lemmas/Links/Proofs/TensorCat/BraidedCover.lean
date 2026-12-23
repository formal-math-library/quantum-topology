import Canon.Lemmas.SphericalCover.Braided
import Canon.Lemmas.TensorCat.PivotalCoverEquivalence
import Canon.Published.TensorCat.BraidedCover

/-!
# The braiding of the pivotal cover and the braiding of the spherical cover

The objects of the spherical cover `TensorCat.SphericalCover C` are the objects of `C` with a
two-sided dual on which the two traces agree. If `C` is braided, so is its spherical cover, with the
braiding `TensorCat.SphericalCover.braidingIso`. For a fusion category over an algebraically closed
field the monoidal functor `TensorCat.PivotalCover.toSphericalCover` is an equivalence of the
pivotal cover with the spherical cover. If the fusion category is braided, then this equivalence is
braided for the braiding `Published.TensorCat.braidedPivotalCover` of the pivotal cover.

## Main results

* `Published.Links.BraidedCover.toSphericalCoverBraided`: the equivalence is braided.
* `Published.Links.BraidedCover.braidingIso_eq`: the two braidings correspond to each other.
* `Published.Links.BraidedCover.eq_braidingIso_iff`: for any braided category the braiding of the
  spherical cover is that of the category.
-/

universe w v u

noncomputable section

namespace Published.Links.BraidedCover

open CategoryTheory MonoidalCategory _root_.TensorCat

/-- **For any braided category** the braiding `TensorCat.SphericalCover.braidingIso` is the only
isomorphism of the spherical cover which is the braiding of the underlying objects. -/
theorem eq_braidingIso_iff {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A B : SphericalCover C} {e : A ⊗ B ≅ B ⊗ A} :
    e = SphericalCover.braidingIso A B ↔ (SphericalCover.forget C).mapIso e = β_ A.obj B.obj :=
  ⟨fun h => h ▸ rfl, fun h => Iso.ext (SphericalCover.hom_ext (congrArg Iso.hom h))⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C] [BraidedCategory C]

attribute [local instance] Published.TensorCat.braidedPivotalCover

/-- The equivalence of the pivotal cover of a braided fusion category with its spherical cover. -/
abbrev toSphericalCover : (PivotalCover k C).1 ⥤ SphericalCover C :=
  PivotalCover.toSphericalCover k (canonicalFourthDual.family k C)

/-- The equivalence of the pivotal cover with the spherical cover of a braided fusion category is
braided, for the braiding `Published.TensorCat.braidedPivotalCover` of the pivotal cover and the
braiding `TensorCat.SphericalCover.braidingIso` of the spherical cover. -/
@[reducible]
def toSphericalCoverBraided : (toSphericalCover k (C := C)).Braided where
  braided X Y := SphericalCover.hom_ext <| by
    change 𝟙 (X.obj ⊗ Y.obj) ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 (Y.obj ⊗ X.obj)
    rw [Category.id_comp, Category.comp_id]

/-- **The braiding of the spherical cover.** The equivalence of the pivotal cover with the spherical
cover of a braided fusion category carries the braiding `Published.TensorCat.braidedPivotalCover` to
the braiding `TensorCat.SphericalCover.braidingIso`. -/
theorem braidingIso_eq (X Y : (PivotalCover k C).1) :
    SphericalCover.braidingIso ((toSphericalCover k).obj X) ((toSphericalCover k).obj Y) =
      Functor.Monoidal.μIso (toSphericalCover k) X Y ≪≫ (toSphericalCover k).mapIso (β_ X Y) ≪≫
        (Functor.Monoidal.μIso (toSphericalCover k) Y X).symm := by
  let := toSphericalCoverBraided k (C := C)
  refine Iso.ext ?_
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.map_braiding]
  simp only [Iso.symm_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc,
    Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc, Category.comp_id]
  rfl

end Published.Links.BraidedCover
