import Canon.Lemmas.Frobenius.Handle

/-!
# The group algebra with a multiple of the coefficient of the identity

For a finite group `G` and a unit `c` of the commutative semiring `R`, the linear form
`a ↦ c * a 1` on the group algebra `R[G]`, the coefficient of the identity multiplied by `c`,
has the copairing `(c⁻¹ g, g⁻¹)`, so it gives a coalgebra structure
(`Frobenius.coalgebraOfCopairing`) which satisfies the Frobenius laws. Its coproduct is
`a ↦ c⁻¹ • ∑ g, (a * g) ⊗ g⁻¹`, and the product of the coproduct of `1` is `(|G| * c⁻¹) • 1`.
For `c = 1 / |G|` this is the normalisation of two-dimensional gauge theory with a finite
group, where the coefficient of the identity is divided by the order of the group.
-/

open scoped TensorProduct

namespace Frobenius

variable (R : Type*) (G : Type*) [CommSemiring R] [Group G] [Fintype G] (c : Rˣ)

/-- First copairing identity for the group algebra with `c` times the coefficient of the
identity, with pairs `(c⁻¹ g, g⁻¹)`. -/
theorem scaledGroupForm_left (a : MonoidAlgebra R G) :
    ∑ g : G, ((c : R) • groupForm R G) (a * MonoidAlgebra.single g (↑c⁻¹ : R)) •
      MonoidAlgebra.single g⁻¹ (1 : R) = a := by
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (groupForm_left R G a)
  have h : a * MonoidAlgebra.single g (↑c⁻¹ : R) =
      (↑c⁻¹ : R) • (a * MonoidAlgebra.single g (1 : R)) := by
    rw [← mul_smul_comm, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, Units.mul_inv_cancel_left]

/-- Second copairing identity for the group algebra with `c` times the coefficient of the
identity. -/
theorem scaledGroupForm_right (a : MonoidAlgebra R G) :
    ∑ g : G, ((c : R) • groupForm R G) (MonoidAlgebra.single g⁻¹ 1 * a) •
      MonoidAlgebra.single g (↑c⁻¹ : R) = a := by
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (groupForm_right R G a)
  rw [LinearMap.smul_apply, smul_eq_mul, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single,
    smul_eq_mul, smul_eq_mul, mul_one, mul_right_comm, Units.mul_inv, one_mul]

/-- The coalgebra structure on the group algebra of a finite group whose counit is `c` times the
coefficient of the identity, for a unit `c`, and whose coproduct is
`a ↦ ∑ g, (a * c⁻¹ g) ⊗ g⁻¹`. -/
@[reducible]
noncomputable def scaledGroupCoalgebra : Coalgebra R (MonoidAlgebra R G) :=
  coalgebraOfCopairing ((c : R) • groupForm R G) Finset.univ
    (fun g => MonoidAlgebra.single g (↑c⁻¹ : R)) (fun g => MonoidAlgebra.single g⁻¹ 1)
    (scaledGroupForm_left R G c) (scaledGroupForm_right R G c)

/-- For the group algebra of a finite group with `c` times the coefficient of the identity as
counit, `μ (Δ 1)` is `|G| * c⁻¹` times the identity. -/
theorem mul'_comul_one_scaledGroup :
    LinearMap.mul' R (MonoidAlgebra R G) ((scaledGroupCoalgebra R G c).comul 1) =
      ((Fintype.card G : R) * (↑c⁻¹ : R)) • (1 : MonoidAlgebra R G) := by
  change LinearMap.mul' R (MonoidAlgebra R G) (copairingComul R _ _ _ 1) = _
  rw [mul'_copairingComul_one]
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def, mul_smul, Nat.cast_smul_eq_nsmul]

end Frobenius
