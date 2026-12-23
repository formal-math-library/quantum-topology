import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Lemmas.Category.Unitary.HomSpace
import Canon.Published3.TensorCat.HomInner

/-!
# Inner products of morphisms in a unitary category

Some proofs use the form `f† g` on the morphisms into an object `Y` whose endomorphisms are the
scalars.  The official inner product is on the morphisms out of such an object.  The adjoint carries
one to the other and exchanges the two arguments.
-/

universe v u

open CategoryTheory

namespace Published3.Links.HomForm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- An object with scalar endomorphisms. -/
theorem bijective_algebraMap (Y : C) [h : Canon.HasScalarEnd_o ℂ Y] :
    Function.Bijective (algebraMap ℂ (End Y)) :=
  h.bijective_smul_id

/-- **Inner products of morphisms.** The form of two morphisms into `Y` is the inner product of
their adjoints, in the other order. -/
theorem homForm_eq_homInner [MonoidalCategory C] (U : Canon.MonoidalUnitaryStructure C) {W Y : C}
    [Canon.HasScalarEnd_o ℂ Y] (f g : W ⟶ Y) :
    letI := UnitaryFusion.daggerCategory U
    U.homForm f g = homInner (bijective_algebraMap Y) (U.dagger g) (U.dagger f) := by
  refine Canon.endScalar_eq_iff.2 ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply (Equiv.ofBijective _ (bijective_algebraMap Y)) _).symm
  exact congrArg (U.dagger f ≫ ·) (U.dagger_dagger g).symm

end Published3.Links.HomForm
