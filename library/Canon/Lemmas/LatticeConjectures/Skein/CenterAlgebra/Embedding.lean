/-
The embedding of a premodular category into its modular centre.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# A premodular category inside a modular one

A premodular category `C` over an algebraically closed field of characteristic zero lies in its
Drinfeld centre by the braided functor `DrinfeldCenter.ofBraided C`, which is fully faithful and
linear (`DrinfeldCenter.full_ofBraided`, `faithful_ofBraided`, `linear_ofBraided`). The twist
and the dimensions are kept, and the centre is modular with non-zero dimension, so that the
Kirby rings of the centre can probe the morphisms of `C`.

## Main results

* `LatticeConjectures.Skein.exists_modular_centre_extends`: the twist of the centre.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace LatticeConjectures.Skein

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The centre of a premodular category is modular for a twist that extends the given one along
the embedding by the braiding; dimensions are kept. -/
theorem exists_modular_centre_extends (hC : IsPremodular k θ) :
    letI : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
    ∃ θZ : 𝟭 (DrinfeldCenter C) ≅ 𝟭 (DrinfeldCenter C),
      IsModular k θZ ∧ premodularDim k θZ ≠ 0 ∧
        (∀ X : C, (DrinfeldCenter.ofBraided C).map (θ.hom.app X) =
          θZ.hom.app ((DrinfeldCenter.ofBraided C).obj X)) ∧
        ∀ X : C, ribbonScalarDim k θZ ((DrinfeldCenter.ofBraided C).obj X) =
          ribbonScalarDim k θ X := by
  obtain ⟨hF, hθ⟩ := hC
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  let _ : PivotalCategoryB C := twistPivotal θ hθ.1
  have : IsSpherical C := hθ.isSpherical_twistPivotal
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hF hdim
  have hθC : pivotalTwist C pivotalIso pivotalIso_naturality = θ := hθ.1.pivotalTwist_twistPivotal
  have := hmod.1.1
  refine ⟨_, hmod, ?_, fun X => ?_, fun X => ?_⟩
  · exact ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _ hmod.1 fun W _ =>
      IsLocallyFinite.bijective_algebraMap_end k W).mp hmod).1
  · conv_lhs => rw [← hθC]
    exact DrinfeldCenter.map_pivotalTwist_ofBraided X
  · rw [ribbonScalarDim_pivotalTwist, DrinfeldCenter.scalarDim_eq_forget,
      ← ribbonScalarDim_pivotalTwist, hθC]
    rfl

end LatticeConjectures.Skein
