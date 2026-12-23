import Canon.Lemmas.Hopf.DoubleOfGroup.Defs

/-!
# The Drinfeld double of a finite group: the algebra

The product `δ_a b * δ_c d = [a = b c b⁻¹] δ_a (b d)` makes `D(G)` an algebra over `k`.
-/

namespace HopfAlgebra.GroupDouble

variable {k G : Type*} [CommRing k]

/-- A sum is evaluated coefficient by coefficient. -/
theorem add_apply (x y : GroupDouble k G) (p : G × G) :
    (x + y : GroupDouble k G) p = x p + y p := rfl
/-- The coefficients of zero vanish. -/
theorem zero_apply (p : G × G) : (0 : GroupDouble k G) p = 0 := rfl
/-- A scalar multiple is evaluated coefficient by coefficient. -/
theorem smul_apply (r : k) (x : GroupDouble k G) (p : G × G) :
    (r • x : GroupDouble k G) p = r * x p := rfl

variable [Group G] [Fintype G]

/-- The coefficients of a product. -/
theorem mul_apply (x y : GroupDouble k G) (p : G × G) :
    (x * y : GroupDouble k G) p =
      ∑ b : G, (x : G × G → k) (p.1, b) * (y : G × G → k) (b⁻¹ * p.1 * b, b⁻¹ * p.2) := rfl

/-- The product of `D(G)` is associative. -/
private theorem mul_assoc' (x y z : GroupDouble k G) : x * y * z = x * (y * z) := by
  funext p
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft d⁻¹) _ _ fun b => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- The product of `D(G)` is additive in its second argument. -/
private theorem mul_add' (x y z : GroupDouble k G) : x * (y + z) = x * y + x * z := by
  funext p; simp [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]
/-- The product of `D(G)` is additive in its first argument. -/
private theorem add_mul' (x y z : GroupDouble k G) : (x + y) * z = x * z + y * z := by
  funext p; simp [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]
/-- Zero times an element of `D(G)` is zero. -/
private theorem zero_mul' (x : GroupDouble k G) : 0 * x = 0 := by
  funext p; simp [mul_apply, zero_apply]
/-- An element of `D(G)` times zero is zero. -/
private theorem mul_zero' (x : GroupDouble k G) : x * 0 = 0 := by
  funext p; simp [mul_apply, zero_apply]
/-- Scalars leave the first factor of a product of `D(G)`. -/
private theorem smul_mul' (r : k) (x y : GroupDouble k G) : r • x * y = r • (x * y) := by
  funext p; simp [mul_apply, smul_apply, Finset.mul_sum, mul_assoc]
/-- Scalars leave the second factor of a product of `D(G)`. -/
private theorem mul_smul' (r : k) (x y : GroupDouble k G) : x * r • y = r • (x * y) := by
  funext p; simp [mul_apply, smul_apply, Finset.mul_sum, mul_left_comm]

variable [DecidableEq G]

omit [Fintype G] in
/-- The coefficients of the unit: `1` at `(a, 1)` and `0` elsewhere. -/
theorem one_apply (p : G × G) : (1 : GroupDouble k G) p = if p.2 = 1 then 1 else 0 := rfl

omit [Group G] in
/-- The coefficients of `δ_a b`: `1` at `(a, b)` and `0` elsewhere. -/
theorem single_apply (a b : G) (p : G × G) :
    (single k a b : GroupDouble k G) p = if p = (a, b) then 1 else 0 := by
  change (Pi.basisFun k (G × G) (a, b) : G × G → k) p = _
  rw [Pi.basisFun_apply, Pi.single_apply]

/-- The unit of `D(G)` is a left unit. -/
private theorem one_mul' (x : GroupDouble k G) : 1 * x = x := by
  funext p
  simp [mul_apply, one_apply]
/-- The unit of `D(G)` is a right unit. -/
private theorem mul_one' (x : GroupDouble k G) : x * 1 = x := by
  funext p
  rw [mul_apply, Finset.sum_eq_single p.2]
  · simp [one_apply]
  · intro b _ hb; simp [one_apply, inv_mul_eq_one, hb]
  · simp

/-- `D(G)` is a ring. -/
instance : Ring (GroupDouble k G) where
  __ := (inferInstance : AddCommGroup (GroupDouble k G))
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

/-- `D(G)` is an algebra over the ring of coefficients. -/
noncomputable instance : Algebra k (GroupDouble k G) := Algebra.ofModule smul_mul' mul_smul'

end HopfAlgebra.GroupDouble
