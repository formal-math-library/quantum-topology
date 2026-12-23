/-
The sum of the elements of a finite group in its group algebra, and the coefficient of the unit
as a linear form on a group algebra.
-/
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The sum of a finite group in its group algebra

For a finite group `G` and a commutative semiring `R`, the element `Hopf.groupSum R G = ∑ g` of
the group algebra `R[G]` absorbs products: `x * groupSum = ε x • groupSum = groupSum * x`, where
`ε` is the counit of Mathlib's Hopf algebra structure on `R[G]` (the sum of the coefficients).
Conversely an element that is fixed by left (or right) multiplication by all group elements has
constant coefficients.

For any group `G`, the linear form `Hopf.coeffOne R G` reads off the coefficient of the unit.

Everything here is stated in Mathlib's vocabulary.
-/

open Coalgebra

namespace Hopf

variable {R G : Type*} [CommSemiring R] [Group G]

/-- The sum of all elements of a finite group, in its group algebra. -/
noncomputable def groupSum (R G : Type*) [CommSemiring R] [Group G] [Fintype G] :
    MonoidAlgebra R G :=
  ∑ g : G, MonoidAlgebra.single g 1

/-- Every coefficient of the sum of the group is `1`. -/
theorem groupSum_coeff [Fintype G] (g : G) : (groupSum R G).coeff g = 1 := by
  classical
  unfold groupSum
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp

/-- A group element times the sum of the group is the sum of the group. -/
theorem single_mul_groupSum [Fintype G] (h : G) (r : R) :
    MonoidAlgebra.single h r * groupSum R G = r • groupSum R G := by
  classical
  unfold groupSum
  rw [Finset.mul_sum, Finset.smul_sum]
  simp only [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single, smul_eq_mul]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => MonoidAlgebra.single g r)

/-- The sum of the group times a group element is the sum of the group. -/
theorem groupSum_mul_single [Fintype G] (h : G) (r : R) :
    groupSum R G * MonoidAlgebra.single h r = r • groupSum R G := by
  classical
  unfold groupSum
  rw [Finset.sum_mul, Finset.smul_sum]
  simp only [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g => MonoidAlgebra.single g r)

/-- `x * ∑ g = ε x • ∑ g` in the group algebra of a finite group. -/
theorem mul_groupSum [Fintype G] (x : MonoidAlgebra R G) :
    x * groupSum R G = counit (R := R) x • groupSum R G := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [MonoidAlgebra.of_apply, single_mul_groupSum]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | smul r x hx => rw [smul_mul_assoc, hx, map_smul, smul_assoc]

/-- `(∑ g) * x = ε x • ∑ g` in the group algebra of a finite group. -/
theorem groupSum_mul [Fintype G] (x : MonoidAlgebra R G) :
    groupSum R G * x = counit (R := R) x • groupSum R G := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [MonoidAlgebra.of_apply, groupSum_mul_single]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
  | smul r x hx => rw [mul_smul_comm, hx, map_smul, smul_assoc]

/-- The counit of the sum of a finite group is the order of the group. -/
theorem counit_groupSum [Fintype G] :
    counit (R := R) (groupSum R G) = (Fintype.card G : R) := by
  unfold groupSum
  simp

/-- An element of a group algebra fixed by left multiplication by every group element has
constant coefficients. -/
theorem coeff_eq_coeff_one_of_single_mul (Λ : MonoidAlgebra R G)
    (h : ∀ g : G, MonoidAlgebra.single g (1 : R) * Λ = Λ) (g : G) : Λ.coeff g = Λ.coeff 1 := by
  have h1 := congrArg (fun f : MonoidAlgebra R G => f.coeff g) (h g)
  simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel] at h1
  exact h1.symm

/-- An element of a group algebra fixed by right multiplication by every group element has
constant coefficients. -/
theorem coeff_eq_coeff_one_of_mul_single (Λ : MonoidAlgebra R G)
    (h : ∀ g : G, Λ * MonoidAlgebra.single g (1 : R) = Λ) (g : G) : Λ.coeff g = Λ.coeff 1 := by
  have h1 := congrArg (fun f : MonoidAlgebra R G => f.coeff g) (h g)
  simp only [MonoidAlgebra.coeff_mul_single_apply, mul_one, mul_inv_cancel] at h1
  exact h1.symm

/-- An element of the group algebra of a finite group with constant coefficients is a multiple
of the sum of the group. -/
theorem eq_smul_groupSum_of_coeff_eq [Fintype G] (Λ : MonoidAlgebra R G)
    (h : ∀ g : G, Λ.coeff g = Λ.coeff 1) : Λ = Λ.coeff 1 • groupSum R G := by
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, groupSum_coeff, h g, smul_eq_mul, mul_one]

/-- An element of the group algebra of an infinite group with constant coefficients is zero. -/
theorem eq_zero_of_coeff_eq [Infinite G] (Λ : MonoidAlgebra R G)
    (h : ∀ g : G, Λ.coeff g = Λ.coeff 1) : Λ = 0 := by
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset Λ.coeff.support
  have h1 : Λ.coeff 1 = 0 := by rw [← h g]; exact Finsupp.notMem_support_iff.mp hg
  ext g'
  rw [h g', h1]
  rfl

/-- The coefficient of the unit of the group, as a linear form on the group algebra. -/
noncomputable def coeffOne (R G : Type*) [CommSemiring R] [Group G] : MonoidAlgebra R G →ₗ[R] R :=
  Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The linear form `coeffOne` reads the coefficient of the unit. -/
theorem coeffOne_apply (x : MonoidAlgebra R G) : coeffOne R G x = x.coeff 1 := rfl

/-- The coefficient of the unit in a group element. -/
theorem coeffOne_single [DecidableEq G] (g : G) (r : R) :
    coeffOne R G (MonoidAlgebra.single g r) = if g = 1 then r else 0 := by
  rw [coeffOne_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

end Hopf
