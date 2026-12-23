/-
The structure tensor of a Lie algebra with an invariant form.
-/
import Canon.Lemmas.Jacobi.TensorSum
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The structure tensor of a Lie algebra with an invariant form

In an orthonormal basis `b` of a Lie algebra with an invariant form `B` the numbers
`-B ⁅b x, b y⁆ (b z)` are alternating and satisfy the Jacobi identity in the form of the IHX
relation, and a representation turns commutators into contractions with them.

## Main results

* `Published3.LieWeight.isStructureTensor`
* `Published3.LieWeight.sum_smul_map`
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.LieWeight

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm K L}
  (b : Module.Basis ι K L)

/-- The coordinates in an orthonormal basis are the values of the form. -/
theorem sum_smul_self (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x : L) :
    ∑ i, B x (b i) • b i = x := by
  have h (i : ι) : B x (b i) = b.repr x i := by
    conv_lhs => rw [← b.sum_repr x, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [h]
  exact b.sum_repr x

/-- The value of the form at two elements is the sum of the products of their coordinates. -/
theorem sum_mul (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x y : L) :
    ∑ i, B x (b i) * B y (b i) = B x y := by
  conv_rhs => rw [← sum_smul_self b hb y]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- A form with an orthonormal basis is symmetric. -/
theorem form_comm (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x y : L) :
    B x y = B y x := by
  rw [← sum_mul b hb, ← sum_mul b hb]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- An invariant form with an orthonormal basis is invariant under a cyclic shift of a bracket. -/
theorem neg_form_lie (hB : B.lieInvariant L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x y z : L) :
    -B ⁅x, y⁆ z = B ⁅z, y⁆ x := by
  rw [← lie_skew, map_neg, LinearMap.neg_apply, neg_neg, hB, ← lie_skew z y, map_neg,
    LinearMap.neg_apply, form_comm b hb]

/-- The numbers `-B ⁅b x, b y⁆ (b z)` form a structure tensor. -/
theorem isStructureTensor (hB : B.lieInvariant L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    Jacobi.IsStructureTensor fun x y z => -B ⁅b x, b y⁆ (b z) where
  swap12 x y z := by rw [← lie_skew, map_neg, LinearMap.neg_apply]
  swap23 x y z := by rw [hB, form_comm b hb (b z)]
  jacobi x y z w := by
    simp_rw [neg_form_lie b hB hb (b _)]
    have h (u v : L) : ∑ e, B u (b e) * B v (b e) = B u v := sum_mul b hb u v
    simp_rw [h]
    rw [hB, hB, hB, ← neg_add, ← map_add]
    congr 2
    rw [leibniz_lie (b y), ← lie_skew ⁅b y, b w⁆, ← lie_skew (b y) (b w), lie_neg, neg_neg]

/-- A representation turns a commutator into a contraction with the structure tensor. -/
theorem sum_smul_map (hB : B.lieInvariant L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {A : Type*} [Ring A] [Algebra K A]
    (ρ : L →ₗ⁅K⁆ A) (x y : ι) : ∑ e, (-B ⁅b e, b y⁆ (b x)) • ρ (b e) =
      ρ (b x) * ρ (b y) - ρ (b y) * ρ (b x) := by
  simp_rw [neg_form_lie b hB hb]
  rw [← Ring.lie_def, ← LieHom.map_lie]
  conv_rhs => rw [← sum_smul_self b hb ⁅b x, b y⁆]
  simp

/-- A linear functional of the product of the operators of a list turns the exchange of two
neighbours into a contraction with the structure tensor. -/
theorem sum_mul_functional (hB : B.lieInvariant L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {A : Type*} [Ring A] [Algebra K A]
    (ρ : L →ₗ⁅K⁆ A) (F : A →ₗ[K] K) (l l' : List ι) (x y : ι) :
    ∑ e, -B ⁅b e, b y⁆ (b x) * F ((l ++ e :: l').map fun a => ρ (b a)).prod =
      F ((l ++ x :: y :: l').map fun a => ρ (b a)).prod -
        F ((l ++ y :: x :: l').map fun a => ρ (b a)).prod := by
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← map_sub, ← mul_sub, ← mul_assoc, ← mul_assoc, ← sub_mul, ← sum_smul_map b hB hb,
    Finset.sum_mul, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun e _ => by
    rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]

end Published3.LieWeight
