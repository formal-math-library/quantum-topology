import Canon.Lemmas.Frobenius.Handle
import Mathlib.GroupTheory.GroupAction.CardCommute

/-!
# The centre of the group algebra of a finite group

For a group `G` and a commutative semiring `R`, an element of the group algebra `R[G]` is
central if and only if its coefficients are constant on the conjugacy classes of `G`
(`Frobenius.mem_center_groupAlgebra_iff`): the centre consists of the class functions on `G`,
under convolution.

For a finite group `G` whose order is invertible in `R` and every unit `c` of `R`, the centre
carries the linear form `z ↦ c * z 1`, the coefficient of the identity multiplied by `c`
(`Frobenius.centerForm`). With `P a = |G|⁻¹ • ∑ h, h * a * h⁻¹`, the average of the conjugates
of `a` (`Frobenius.conjAverage`, a projection onto the centre), the pairs `(c⁻¹ • P g, P g⁻¹)`
are a copairing for this form, so it gives a coalgebra structure on the centre
(`Frobenius.centerCoalgebra`, by `Frobenius.coalgebraOfCopairing`) which satisfies the Frobenius
laws. The counit of `μ (Δ 1)` is the number of conjugacy classes of `G`
(`Frobenius.centerForm_mul'_comul_one`), and for every character `χ` of `G` the element
`|G|⁻¹ • ∑ g, χ g • g` is a central idempotent.
-/

open scoped TensorProduct

namespace Frobenius

variable (R : Type*) (G : Type*) [CommSemiring R] [Group G]

/-- An element of the group algebra is central if and only if its coefficients are constant on
the conjugacy classes of the group: the centre consists of the class functions. -/
theorem mem_center_groupAlgebra_iff {a : MonoidAlgebra R G} :
    a ∈ Subalgebra.center R (MonoidAlgebra R G) ↔
      ∀ g h : G, a.coeff (h * g * h⁻¹) = a.coeff g := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro ha g h
    have h1 := congrArg (fun b : MonoidAlgebra R G => b.coeff (h * g))
      (ha (MonoidAlgebra.single h 1))
    simpa [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply]
      using h1.symm
  · intro ha b
    induction b using MonoidAlgebra.induction_on with
    | of x =>
      rw [MonoidAlgebra.of_apply]
      apply MonoidAlgebra.coeff_injective
      ext y
      rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply, one_mul,
        mul_one]
      have h1 := ha (y * x⁻¹) x⁻¹
      rwa [inv_inv, mul_assoc, inv_mul_cancel_right] at h1
    | add f g hf hg => rw [add_mul, mul_add, hf, hg]
    | smul r f hf => rw [smul_mul_assoc, mul_smul_comm, hf]

variable (c : Rˣ)

/-- The linear form `z ↦ c * z 1` on the centre of the group algebra: the coefficient of the
identity multiplied by `c`. -/
noncomputable def centerForm : Subalgebra.center R (MonoidAlgebra R G) →ₗ[R] R :=
  (c : R) • (groupForm R G ∘ₗ (Subalgebra.center R (MonoidAlgebra R G)).val.toLinearMap)

/-- `centerForm` is `c` times the coefficient of the identity. -/
theorem centerForm_apply (z : Subalgebra.center R (MonoidAlgebra R G)) :
    centerForm R G c z = (c : R) * (z : MonoidAlgebra R G).coeff 1 := rfl

variable [Fintype G]

/-- In the group algebra of a finite group, a group element commutes with the sum of the
conjugates `h * a * h⁻¹` of an element `a`. -/
theorem single_mul_sum_conj (x : G) (a : MonoidAlgebra R G) :
    MonoidAlgebra.single x (1 : R) *
        ∑ h : G, MonoidAlgebra.single h (1 : R) * a * MonoidAlgebra.single h⁻¹ (1 : R) =
      (∑ h : G, MonoidAlgebra.single h (1 : R) * a * MonoidAlgebra.single h⁻¹ (1 : R)) *
        MonoidAlgebra.single x (1 : R) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Equiv.sum_comp (Equiv.mulLeft x⁻¹)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, ← mul_assoc, ← mul_assoc,
    MonoidAlgebra.single_mul_single, mul_inv_cancel_left, mul_one, mul_assoc, mul_assoc,
    MonoidAlgebra.single_mul_single, mul_one, mul_assoc]

variable [Invertible (Fintype.card G : R)]

/-- The average of the conjugates, `a ↦ |G|⁻¹ • ∑ h, h * a * h⁻¹`, on the group algebra of a
finite group whose order is invertible. -/
noncomputable def conjAverage : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  ⅟(Fintype.card G : R) • ∑ h : G, LinearMap.mulLeft R (MonoidAlgebra.single h (1 : R)) ∘ₗ
    LinearMap.mulRight R (MonoidAlgebra.single h⁻¹ (1 : R))

/-- The value of `conjAverage` at `a` is `|G|⁻¹ • ∑ h, h * a * h⁻¹`. -/
theorem conjAverage_apply (a : MonoidAlgebra R G) :
    conjAverage R G a = ⅟(Fintype.card G : R) •
      ∑ h : G, MonoidAlgebra.single h (1 : R) * a * MonoidAlgebra.single h⁻¹ (1 : R) := by
  simp [conjAverage, LinearMap.sum_apply, mul_assoc]

/-- The average of the conjugates of an element is central. -/
theorem conjAverage_mem_center (a : MonoidAlgebra R G) :
    conjAverage R G a ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of x =>
    rw [conjAverage_apply, mul_smul_comm, smul_mul_assoc, MonoidAlgebra.of_apply,
      single_mul_sum_conj]
  | add f g hf hg => rw [add_mul, mul_add, hf, hg]
  | smul r f hf => rw [smul_mul_assoc, mul_smul_comm, hf]

/-- The average of the conjugates of a central element is that element. -/
theorem conjAverage_of_mem_center {z : MonoidAlgebra R G}
    (hz : z ∈ Subalgebra.center R (MonoidAlgebra R G)) : conjAverage R G z = z := by
  rw [Subalgebra.mem_center_iff] at hz
  have h : ∀ h : G, MonoidAlgebra.single h (1 : R) * z * MonoidAlgebra.single h⁻¹ (1 : R) = z :=
    fun h => by
      rw [hz, mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
        ← MonoidAlgebra.one_def, mul_one]
  rw [conjAverage_apply, Finset.sum_congr rfl fun h' _ => h h', Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, invOf_mul_self, one_smul]

/-- The coefficient of the identity of `z * P a`, for a central element `z` and the average `P a`
of the conjugates of `a`, is that of `z * a`. -/
theorem groupForm_mul_conjAverage {z : MonoidAlgebra R G}
    (hz : z ∈ Subalgebra.center R (MonoidAlgebra R G)) (a : MonoidAlgebra R G) :
    groupForm R G (z * conjAverage R G a) = groupForm R G (z * a) := by
  rw [Subalgebra.mem_center_iff] at hz
  have h : ∀ h : G, groupForm R G
      (z * (MonoidAlgebra.single h (1 : R) * a * MonoidAlgebra.single h⁻¹ (1 : R))) =
      groupForm R G (z * a) := fun h => by
    rw [← mul_assoc, ← mul_assoc, ← hz, mul_assoc (MonoidAlgebra.single h (1 : R))]
    simp [groupForm_apply, MonoidAlgebra.coeff_mul_single_apply,
      MonoidAlgebra.coeff_single_mul_apply]
  rw [conjAverage_apply, mul_smul_comm, map_smul, Finset.mul_sum, map_sum,
    Finset.sum_congr rfl fun h' _ => h h', Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, invOf_mul_self, one_smul]

/-- The coefficients of `|G|⁻¹ • ∑ g, χ g • g`, for a character `χ` of a finite group. -/
theorem coeff_smul_sum_single_char (χ : G →* Rˣ) (x : G) :
    (⅟(Fintype.card G : R) • ∑ g : G, MonoidAlgebra.single g (χ g : R)).coeff x =
      ⅟(Fintype.card G : R) * (χ x : R) := by
  classical simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- For a character `χ` of a finite group with invertible order, the element
`|G|⁻¹ • ∑ g, χ g • g` of the group algebra is an idempotent. -/
theorem smul_sum_single_char_mul_self (χ : G →* Rˣ) :
    (⅟(Fintype.card G : R) • ∑ g : G, MonoidAlgebra.single g (χ g : R)) *
        (⅟(Fintype.card G : R) • ∑ g : G, MonoidAlgebra.single g (χ g : R)) =
      ⅟(Fintype.card G : R) • ∑ g : G, MonoidAlgebra.single g (χ g : R) := by
  rw [smul_mul_smul_comm, Finset.sum_mul_sum]
  have key : ∀ a : G, ∑ b : G, MonoidAlgebra.single a (χ a : R) *
      MonoidAlgebra.single b (χ b : R) = ∑ m : G, MonoidAlgebra.single m (χ m : R) := by
    intro a
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MonoidAlgebra.single_mul_single, Equiv.coe_mulLeft, map_mul, Units.val_mul]
  rw [Finset.sum_congr rfl fun a _ => key a, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_assoc, invOf_mul_self, mul_one]

/-- For a character `χ` of a finite group, the element `|G|⁻¹ • ∑ g, χ g • g` of the group
algebra is central. -/
theorem smul_sum_single_char_mem_center (χ : G →* Rˣ) :
    ⅟(Fintype.card G : R) • ∑ g : G, MonoidAlgebra.single g (χ g : R) ∈
      Subalgebra.center R (MonoidAlgebra R G) := by
  rw [mem_center_groupAlgebra_iff]
  intro g h
  rw [coeff_smul_sum_single_char, coeff_smul_sum_single_char, map_mul, map_mul, map_inv,
    mul_right_comm, mul_inv_cancel, one_mul]

/-- The average of the conjugates as a linear map into the centre of the group algebra. -/
noncomputable def centerProj :
    MonoidAlgebra R G →ₗ[R] Subalgebra.center R (MonoidAlgebra R G) :=
  (conjAverage R G).codRestrict (Subalgebra.toSubmodule (Subalgebra.center R (MonoidAlgebra R G)))
    (conjAverage_mem_center R G)

/-- The underlying element of `centerProj R G a` is the average of the conjugates of `a`. -/
theorem coe_centerProj (a : MonoidAlgebra R G) :
    (centerProj R G a : MonoidAlgebra R G) = conjAverage R G a := rfl

/-- `centerProj` fixes the central elements. -/
theorem centerProj_coe (z : Subalgebra.center R (MonoidAlgebra R G)) :
    centerProj R G (z : MonoidAlgebra R G) = z :=
  Subtype.ext (conjAverage_of_mem_center R G z.2)

/-- First copairing identity for the centre of the group algebra with `c` times the coefficient
of the identity, with pairs `(c⁻¹ • P g, P g⁻¹)`, where `P` is the average of the conjugates. -/
theorem centerForm_left (z : Subalgebra.center R (MonoidAlgebra R G)) :
    ∑ g : G, centerForm R G c (z * (↑c⁻¹ : R) • centerProj R G (MonoidAlgebra.single g 1)) •
      centerProj R G (MonoidAlgebra.single g⁻¹ 1) = z := by
  have h : ∀ g : G,
      centerForm R G c (z * (↑c⁻¹ : R) • centerProj R G (MonoidAlgebra.single g 1)) =
        groupForm R G ((z : MonoidAlgebra R G) * MonoidAlgebra.single g 1) := fun g => by
    rw [mul_smul_comm, map_smul, centerForm_apply, smul_eq_mul, Units.inv_mul_cancel_left]
    exact groupForm_mul_conjAverage R G z.2 _
  calc ∑ g : G, centerForm R G c (z * (↑c⁻¹ : R) • centerProj R G (MonoidAlgebra.single g 1)) •
        centerProj R G (MonoidAlgebra.single g⁻¹ 1)
      = centerProj R G (∑ g : G, groupForm R G ((z : MonoidAlgebra R G) *
          MonoidAlgebra.single g 1) • MonoidAlgebra.single g⁻¹ (1 : R)) := by
        simp only [h, map_sum, map_smul]
    _ = z := by rw [groupForm_left, centerProj_coe]

/-- Second copairing identity for the centre of the group algebra with `c` times the coefficient
of the identity. -/
theorem centerForm_right (z : Subalgebra.center R (MonoidAlgebra R G)) :
    ∑ g : G, centerForm R G c (centerProj R G (MonoidAlgebra.single g⁻¹ 1) * z) •
      (↑c⁻¹ : R) • centerProj R G (MonoidAlgebra.single g 1) = z := by
  have h : ∀ g : G,
      centerForm R G c (centerProj R G (MonoidAlgebra.single g⁻¹ 1) * z) • (↑c⁻¹ : R) •
          centerProj R G (MonoidAlgebra.single g 1) =
        centerProj R G (groupForm R G (MonoidAlgebra.single g⁻¹ 1 * (z : MonoidAlgebra R G)) •
          MonoidAlgebra.single g (1 : R)) := fun g => by
    have hz := Subalgebra.mem_center_iff.mp z.2 (MonoidAlgebra.single g⁻¹ 1)
    rw [mul_comm, centerForm_apply, smul_smul, mul_right_comm, Units.mul_inv, one_mul, hz,
      map_smul]
    congr 1
    exact groupForm_mul_conjAverage R G z.2 _
  rw [Finset.sum_congr rfl fun g _ => h g, ← map_sum, groupForm_right, centerProj_coe]

/-- The coalgebra structure on the centre of the group algebra of a finite group with invertible
order whose counit is `c` times the coefficient of the identity, for a unit `c`, and whose
coproduct is `z ↦ c⁻¹ • ∑ g, (z * P g) ⊗ P g⁻¹`, where `P` is the average of the conjugates. -/
@[reducible]
noncomputable def centerCoalgebra : Coalgebra R (Subalgebra.center R (MonoidAlgebra R G)) :=
  coalgebraOfCopairing (centerForm R G c) Finset.univ
    (fun g => (↑c⁻¹ : R) • centerProj R G (MonoidAlgebra.single g 1))
    (fun g => centerProj R G (MonoidAlgebra.single g⁻¹ 1)) (centerForm_left R G c)
    (centerForm_right R G c)

/-- For the centre of the group algebra of a finite group with `c` times the coefficient of the
identity as counit, the counit of `μ (Δ 1)` is the number of conjugacy classes of the group. -/
theorem centerForm_mul'_comul_one :
    centerForm R G c (LinearMap.mul' R (Subalgebra.center R (MonoidAlgebra R G))
      ((centerCoalgebra R G c).comul 1)) = (Nat.card (ConjClasses G) : R) := by
  classical
  change centerForm R G c (LinearMap.mul' R _ (copairingComul R _ _ _ 1)) = _
  rw [mul'_copairingComul_one, map_sum]
  have h : ∀ g : G, centerForm R G c ((↑c⁻¹ : R) • centerProj R G (MonoidAlgebra.single g 1) *
      centerProj R G (MonoidAlgebra.single g⁻¹ 1)) =
      ⅟(Fintype.card G : R) * ∑ h : G, if Commute g h then 1 else 0 := by
    intro g
    rw [smul_mul_assoc, map_smul, centerForm_apply, smul_eq_mul, Units.inv_mul_cancel_left]
    refine (groupForm_mul_conjAverage R G (centerProj R G (MonoidAlgebra.single g 1)).2
      (MonoidAlgebra.single g⁻¹ 1)).trans ?_
    rw [coe_centerProj, conjAverage_apply, smul_mul_assoc, map_smul, Finset.sum_mul, map_sum,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [groupForm_apply, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.coeff_single]
    rw [Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, commute_iff_eq, eq_comm]
  have hcard : (∑ g : G, ∑ h : G, if Commute g h then (1 : R) else 0) =
      (Nat.card (ConjClasses G) : R) * (Fintype.card G : R) := by
    rw [← Fintype.sum_prod_type' (f := fun g h : G => if Commute g h then (1 : R) else 0),
      Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      card_comm_eq_card_conjClasses_mul_card, Nat.cast_mul, Nat.card_eq_fintype_card (α := G)]
  rw [Finset.sum_congr rfl fun g _ => h g, ← Finset.mul_sum, hcard, mul_comm, mul_assoc,
    mul_invOf_self, mul_one]

end Frobenius
