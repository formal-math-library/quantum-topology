/-
Gauss sums of quadratic forms on finite abelian groups.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.QuadraticForm
import Mathlib.Data.Complex.Basic

/-!
# Gauss sums of quadratic forms on finite abelian groups

The bicharacter of a quadratic form on a finite abelian group is a matrix.  If it has an inverse
that takes the value one on the inverse of the form, the Gauss sum is a square root of the order.

## Main definitions

* `FurtherNotions.QuadraticGauss.semion`: the quadratic form with the value `i` on the group of order
  two.

## Main results

* `FurtherNotions.QuadraticGauss.gauss_of_inverse`: the order is not zero, the form is non-degenerate
  and its Gauss sum is a square root of the order.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace FurtherNotions.QuadraticGauss

open FurtherTheory AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.FiniteGroupFunctions
open UnitQuadraticForm

variable {K : Type u} [Field K] {Γ : Type} [CommGroup Γ] (q : UnitQuadraticForm K Γ)

/-- The bicharacter is one when its second argument is the unit. -/
theorem bichar_one (x : Γ) : q.bichar x 1 = 1 := by
  simp [bichar, UnitQuadraticForm.map_one]

/-- The bicharacter of an inverse in the second argument is the inverse of the bicharacter. -/
theorem bichar_inv (x y : Γ) : q.bichar x y⁻¹ = (q.bichar x y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← bichar_mul_right, inv_mul_cancel, bichar_one])

variable [DecidableEq Γ] [Fintype Γ]

/-- The sum of the values of a bicharacter that is non-degenerate. -/
theorem sum_bichar (h : ∀ y, (∀ x, q.bichar x y = 1) → y = 1) (y : Γ) :
    ∑ x, (q.bichar x y : K) = if y = 1 then (Fintype.card Γ : K) else 0 := by
  split_ifs with hy
  · simp [hy, bichar_one]
  · have : q.character y ≠ 1 := fun e => hy (h y fun x => Units.ext (DFunLike.congr_fun e x))
    exact sum_hom_units_eq_zero _ this

/-- The two Gauss sums of a non-degenerate quadratic form have the order as product. -/
theorem gauss_mul (h : ∀ y, (∀ x, q.bichar x y = 1) → y = 1) :
    (∑ x, (q.toFun x : K)) * ∑ x, (((q.toFun x)⁻¹ : Kˣ) : K) = Fintype.card Γ := by
  have e : ∀ y : Γ, (∑ x, (q.toFun x : K)) * (((q.toFun y)⁻¹ : Kˣ) : K) =
      ∑ x, (q.toFun x : K) * (q.bichar y x⁻¹ : K) := fun y => by
    rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulRight y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bichar_inv, ← Units.val_mul, ← Units.val_mul, Equiv.coe_mulRight, bichar, mul_comm y x]
    refine congrArg _ ?_
    group
    rw [mul_comm (q.toFun (x * y)), mul_comm (q.toFun x), mul_assoc]
    simp [mul_comm]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun y _ => e y, Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_bichar q h]
  simp [UnitQuadraticForm.map_one]

/-- If the matrix of a bicharacter has an inverse that takes the value one on the square of the
inverse quadratic form and this form, the Gauss sum is a square root of the order. -/
theorem gauss_of_inverse (D : Γ → Γ → K)
    (hD : ∀ x z, ∑ y, (q.bichar x y : K) * D y z = if x = z then 1 else 0)
    (h₁ : ∑ x, ∑ z, (((q.toFun x)⁻¹ : Kˣ) : K) * (((q.toFun x)⁻¹ : Kˣ) : K) *
      (((q.toFun z)⁻¹ : Kˣ) : K) * D x z = 1) :
    (Fintype.card Γ : K) ≠ 0 ∧ (∀ y, (∀ x, q.bichar x y = 1) → y = 1) ∧
      (∑ x, (q.toFun x : K)) ^ 2 = Fintype.card Γ := by
  have hD' : ∀ x z, ∑ y, D x y * (q.bichar y z : K) = if x = z then 1 else 0 := by
    have : (Matrix.of D) * (Matrix.of fun x y => (q.bichar x y : K)) = 1 := mul_eq_one_comm.1 (by
      ext x z
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hD x z)
    intro x z
    rw [← Matrix.one_apply, ← this, Matrix.mul_apply]
    rfl
  have h (y : Γ) (hy : ∀ x, q.bichar x y = 1) : y = 1 := by
    by_contra hne
    have e := (hD' 1 y).symm.trans ((Finset.sum_congr rfl fun x _ => by
      rw [hy, bichar_one]).trans (hD' 1 1))
    rw [if_neg (Ne.symm hne), if_pos rfl] at e
    exact zero_ne_one e
  have hn (x z : Γ) : D x z * Fintype.card Γ = q.bichar x z⁻¹ := by
    have e (y : Γ) : ∑ w, (q.bichar y w : K) * q.bichar w z⁻¹ =
        if y = z then (Fintype.card Γ : K) else 0 := by
      rw [← if_congr (mul_inv_eq_one (a := y) (b := z)) rfl rfl, ← sum_bichar q h]
      exact Finset.sum_congr rfl fun w _ => by
        rw [bichar_comm, bichar_mul_right, Units.val_mul]
    calc D x z * Fintype.card Γ = ∑ y, D x y * ∑ w, (q.bichar y w : K) * q.bichar w z⁻¹ := by
          simp [e]
      _ = ∑ w, (∑ y, D x y * q.bichar y w) * q.bichar w z⁻¹ := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = _ := by simp [hD']
  have h0 : (Fintype.card Γ : K) ≠ 0 := fun h0 => by
    have := hn 1 1
    rw [h0, mul_zero, inv_one, bichar_one] at this
    exact zero_ne_one this
  have e : (∑ x, (((q.toFun x)⁻¹ : Kˣ) : K)) ^ 2 = Fintype.card Γ := by
    rw [← one_mul (Fintype.card Γ : K), ← h₁, Finset.sum_mul, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp ((Equiv.inv Γ).trans (Equiv.mulLeft x))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_assoc _ (D x z), hn, bichar, q.map_inv]
    change _ * (((q.toFun (x * z⁻¹))⁻¹ : Kˣ) : K) = _
    push_cast
    field_simp
  refine ⟨h0, h, mul_right_cancel₀ h0 ?_⟩
  rw [← e, ← mul_pow, gauss_mul q h, e, sq]

omit [CommGroup Γ] [DecidableEq Γ] [Fintype Γ] in
/-- If the two factors of a tensor are multiplied by a function `a`, its value at `(x, y)` is
multiplied by `a x * a y`. -/
theorem ev₂_map_mul (a : FiniteGroupFunctions K Γ) (x y : Γ)
    (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) :
    ev₂ K x y (TensorProduct.map (LinearMap.mulLeft K a) (LinearMap.mulRight K a) t) =
      a x * a y * ev₂ K x y t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, mul_add]
  | tmul f g =>
    change a x * f x * (g y * a y) = a x * a y * (f x * g y)
    ring

omit [CommGroup Γ] in
/-- A form on pairs of functions is determined by its values at indicator functions. -/
theorem map_tmul_eq_sum (p : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ →ₗ[K] K)
    (f g : FiniteGroupFunctions K Γ) :
    p (f ⊗ₜ g) = ∑ x, ∑ z, f x * g z * p (delta x ⊗ₜ delta z) := by
  have e (f : FiniteGroupFunctions K Γ) :
      ∑ x, f x • (delta x : FiniteGroupFunctions K Γ) = f := by
    funext y
    have hd (x : Γ) : evalAt y (delta x : FiniteGroupFunctions K Γ) = if y = x then 1 else 0 :=
      delta_apply x y
    change evalAt y (∑ x, f x • (delta x : FiniteGroupFunctions K Γ)) = _
    simp only [map_sum, map_smul, hd, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact Fintype.sum_ite_eq y f
  conv_lhs => rw [← e f, ← e g]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  exact (congrArg p (TensorProduct.smul_tmul_smul _ _ _ _)).trans (map_smul p _ _)

/-- The form with the value `i` on the element of order two: the twists of the semion. -/
def semion : UnitQuadraticForm ℂ (Multiplicative (ZMod 2)) where
  toFun x := Units.mk0 Complex.I Complex.I_ne_zero ^ x.toAdd.val
  map_inv x := congrArg _ (by revert x; decide)
  map_mul_mul x y z := by
    simp only [← pow_add]
    exact pow_eq_pow_of_modEq (n := 4) (by revert x y z; decide) (Units.ext (by simp))

end FurtherNotions.QuadraticGauss

end
