/-
The weights of the special orbifold datum of the group of order two.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.MatrixFusion

/-!
# The weights of the datum of `ℤ/2`

* `FurtherTheory.phi_two_sq`, `FurtherTheory.phi_two_pow_four`: the powers of the volume weight.
* `FurtherTheory.endScalar_psi_two`: the trace of `ψ⁴`, the rank of the algebra.
-/

namespace FurtherTheory

open CategoryTheory MonoidalCategory DefectTQFT.RelationModel

attribute [local instance] braided rightRigid

/-- The square of the volume weight of the datum of `ℤ/2`. -/
theorem phi_two_sq : ((twoDatum.phi ^ 2 : ℂˣ) : ℂ) = 2⁻¹ := by
  change ((twoPhi ^ 2 : ℂˣ) : ℂ) = 2⁻¹
  simp [twoPhi, ← Complex.ofReal_pow]

/-- The fourth power of the volume weight of the datum of `ℤ/2`. -/
theorem phi_two_pow_four : ((twoDatum.phi ^ 4 : ℂˣ) : ℂ) = 4⁻¹ := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Units.val_pow_eq_pow_val, phi_two_sq]
  norm_num

/-- The trace of the identity of the algebra of the datum of `ℤ/2` is its rank. -/
theorem endScalar_id_two :
    TensorCat.endScalar ℂ (TensorCat.ribbonTrace (Iso.refl (𝟭 HMat)) (𝟙 twoAlg)) = 2 := by
  rw [endScalar_ribbonTrace_hMat]
  simp [SLnSkein.RMat.id_apply]

/-- The trace of `ψ⁴` for the datum of `ℤ/2`, in which `ψ` is the identity. -/
theorem endScalar_psi_two :
    TensorCat.endScalar ℂ (TensorCat.ribbonTrace (Iso.refl (𝟭 HMat)) (twoDatum.psi.hom ≫
      twoDatum.psi.hom ≫ twoDatum.psi.hom ≫ twoDatum.psi.hom)) = 2 := by
  have h : twoDatum.psi.hom ≫ twoDatum.psi.hom ≫ twoDatum.psi.hom ≫ twoDatum.psi.hom =
      𝟙 twoDatum.A :=
    (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))
  rw [h]
  exact endScalar_id_two

end FurtherTheory
