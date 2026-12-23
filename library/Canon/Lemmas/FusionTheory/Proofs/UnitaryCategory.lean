/-
The category of a fusion theory is unitary.
-/
import Canon.Lemmas.FusionTheory.Adjoint
import Canon.Lemmas.FusionTheory.UnitaryCoordinates.Twist
import Canon.Models.LatticeConjectures.CategoryWitness
import Canon.TensorCat.Unitary
import Mathlib.Analysis.Matrix.Order

/-!
# The unitary category of a fusion theory

The conjugate transposes of matrices are the adjoints of the morphisms between the objects of a
fusion theory.  With them these objects form a unitary fusion category, and with a braiding of the
theory a unitary braided fusion category, of which the theory gives the coordinates, with the
positive twist.  So fusion theories are unitary fusion categories in coordinates; the converse, that
every unitary fusion category has such coordinates, is `FusionTheory.exists_splittings` and
`FusionTheory.exists_isCoordinatesOf`.

## Main statements

* `FusionTheory.isUnitaryFusion_obj`, `FusionTheory.isUnitaryBraidedFusion_obj`.
* `FusionTheory.isPositiveTwist_isCoordinatesOf_obj`: the coordinates and the positive twist.
-/

universe u

open CategoryTheory MonoidalCategory TensorCat LatticeConjectures.CategoryWitness

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The adjoints of the morphisms between the objects of a fusion theory. -/
noncomputable instance : DaggerCategory T.Obj where
  dagger :=
    { toFun := adjointHom
      map_add' := fun f g => funext fun a => Matrix.conjTranspose_add (f a) (g a)
      map_smul' := fun r f => funext fun a => Matrix.conjTranspose_smul r (f a) }
  dagger_comp := adjointHom_comp
  dagger_dagger := adjointHom_adjointHom

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
/-- The product of a matrix and its adjoint is such a product for a square matrix. -/
theorem exists_mul_conjTranspose_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℂ) : ∃ B : Matrix m m ℂ, A * A.conjTranspose = B * B.conjTranspose := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (Matrix.posSemidef_self_mul_conjTranspose A).nonneg
  exact ⟨B.conjTranspose, by rw [Matrix.conjTranspose_conjTranspose]; exact hB⟩

open scoped ComplexOrder in
/-- **The category of a fusion theory is a unitary fusion category.** -/
theorem isUnitaryFusion_obj : @IsUnitaryFusion T.Obj _ _ _ _ isFusion_obj _ :=
  @IsUnitaryFusion.mk T.Obj _ _ _ _ isFusion_obj _
    (fun _ h => funext fun a => Matrix.conjTranspose_mul_self_eq_zero.1 (congrFun h a))
    (fun f => ⟨fun a => (exists_mul_conjTranspose_eq (f a)).choose,
      funext fun a => (exists_mul_conjTranspose_eq (f a)).choose_spec⟩)
    (fun f g => adjointHom_tensorMap f g) isUnitaryIso_associator
    (fun X => isUnitaryIso_isoOfEquiv (leftUnitEquiv X))
    fun X => isUnitaryIso_isoOfEquiv (rightUnitEquiv X)

/-- **The category of a braided fusion theory is a unitary braided fusion category.** -/
theorem isUnitaryBraidedFusion_obj (B : T.Braiding) :
    @IsUnitaryBraidedFusion T.Obj _ _ _ _ B.braidedCategory isFusion_obj _ :=
  @IsUnitaryBraidedFusion.mk T.Obj _ _ _ _ B.braidedCategory isFusion_obj _ isUnitaryFusion_obj
    B.isUnitaryIso_braidIso

/-- The theory gives the coordinates of this category with its positive twist. -/
theorem isPositiveTwist_isCoordinatesOf_obj (B : T.Braiding) :
    letI := B.braidedCategory
    letI := rightRigidObj T
    IsPositiveTwist (RingHom.id ℂ) B.twistNatIso ∧
      B.IsCoordinatesOf B.twistNatIso (simpleObj T) :=
  letI := B.braidedCategory
  letI := rightRigidObj T
  have h := isPremodular_isCoordinatesOf_obj B
  ⟨h.2.isPositiveTwist h.1, h.2⟩

end FusionTheory
