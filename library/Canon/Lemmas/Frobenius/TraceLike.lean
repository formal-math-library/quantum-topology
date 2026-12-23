/-
Trace-like maps on matrix algebras, the products of the two legs of a central tensor, and the
standard symplectic form.
-/
import Canon.Lemmas.Frobenius.CentralTensor
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

/-!
# Trace-like maps and central tensors of matrix algebras

An additive map `τ` on `Matrix n n k` with `τ (x * y) = τ (y * x)` takes the same value on all
diagonal matrix units, so `τ 1 = card n • τ Eₐₐ`. For a tensor `e = ∑ xᵢ ⊗ yᵢ` of an algebra `A`
the maps `c ↦ ∑ yᵢ * c * xᵢ` (when `e` is central) and `c ↦ ∑ xᵢ * c * yᵢ` (when `e` satisfies the
mirrored condition `e * (z ⊗ 1) = (1 ⊗ z) * e`) are trace-like. Hence in `M₂(ℤ)` neither
`∑ yᵢ xᵢ = 1` for a central `e` nor `∑ xᵢ yᵢ = 1` for a mirrored-central `e` is possible.

The file also contains the standard symplectic form `b(x, y) = x₁ y₂ - x₂ y₁` on `k × k`, a
bilinear form that is not symmetric.

Everything here is stated in terms of Mathlib alone.
-/

open scoped TensorProduct

namespace Frobenius

/-- The standard symplectic form `b(x, y) = x₁ y₂ - x₂ y₁` on `k × k`. -/
def sympForm (k : Type*) [CommRing k] : (k × k) →ₗ[k] (k × k) →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The symplectic form on a pair of vectors. -/
@[simp]
theorem sympForm_apply (k : Type*) [CommRing k] (x y : k × k) :
    sympForm k x y = x.1 * y.2 - x.2 * y.1 := rfl

/-- The symplectic form is alternating. -/
theorem sympForm_self (k : Type*) [CommRing k] (x : k × k) : sympForm k x x = 0 := by
  simp [mul_comm]

/-- The symplectic form is skew-symmetric. -/
theorem sympForm_flip (k : Type*) [CommRing k] (x y : k × k) :
    sympForm k y x = -sympForm k x y := by
  simp only [sympForm_apply]; ring

namespace CentralTensor

section Matrix

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- An additive map `τ` on a matrix algebra with `τ (x * y) = τ (y * x)` satisfies
`τ 1 = card n • τ Eₐₐ`. -/
theorem apply_one_eq_card_nsmul_of_mul_comm {V : Type*} [AddCommMonoid V]
    (τ : Matrix n n k →+ V) (h : ∀ x y : Matrix n n k, τ (x * y) = τ (y * x)) (a : n) :
    τ 1 = Fintype.card n • τ (Matrix.single a a 1) := by
  have hb : ∀ b : n, τ (Matrix.single b b 1) = τ (Matrix.single a a 1) := by
    intro b
    have h1 : Matrix.single b b (1 : k) = Matrix.single b a 1 * Matrix.single a b 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have h2 : Matrix.single a a (1 : k) = Matrix.single a b 1 * Matrix.single b a 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    rw [h1, h, ← h2]
  have h1 : (1 : Matrix n n k) = ∑ b : n, Matrix.single b b 1 := by
    rw [Matrix.sum_single_one]
  rw [h1, map_sum, Finset.sum_congr rfl fun b _ => hb b, Finset.sum_const, Finset.card_univ]

/-- In `M₂(ℤ)` the identity matrix is not twice another matrix. -/
theorem one_ne_two_nsmul_int (x : Matrix (Fin 2) (Fin 2) ℤ) :
    (1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2 • x := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp only [Matrix.one_apply_eq, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1
  omega

end Matrix

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The sandwich map is additive in the middle element. -/
theorem sandwich_add_left (c c' : A) (t : A ⊗[k] A) :
    sandwich k (c + c') t = sandwich k c t + sandwich k c' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_add, add_mul]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The sandwich map at the middle element `0` vanishes. -/
theorem sandwich_zero_left (t : A ⊗[k] A) : sandwich k (0 : A) t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- `∑ (xᵢ z) c yᵢ` is the sandwich of `z * c`. -/
theorem sandwich_mul_tmul_one (c z : A) (t : A ⊗[k] A) :
    sandwich k c (t * (z ⊗ₜ[k] (1 : A))) = sandwich k (z * c) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- `∑ xᵢ c (z yᵢ)` is the sandwich of `c * z`. -/
theorem sandwich_one_tmul_mul (c z : A) (t : A ⊗[k] A) :
    sandwich k c (((1 : A) ⊗ₜ[k] z) * t) = sandwich k (c * z) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- If `e * (z ⊗ 1) = (1 ⊗ z) * e` for all `z`, then `c ↦ ∑ xᵢ c yᵢ` is trace-like. -/
theorem sandwich_mul_comm_of_mirrored {e : A ⊗[k] A}
    (he : ∀ z : A, e * (z ⊗ₜ[k] (1 : A)) = ((1 : A) ⊗ₜ[k] z) * e) (c z : A) :
    sandwich k (z * c) e = sandwich k (c * z) e := by
  rw [← sandwich_mul_tmul_one, he, sandwich_one_tmul_mul]

/-- The linear map `A ⊗ A → A` sending `x ⊗ y` to `y * c * x`. -/
noncomputable def oppSandwich (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (c : A) : A ⊗[k] A →ₗ[k] A :=
  sandwich k c ∘ₗ (TensorProduct.comm k A A).toLinearMap

/-- The opposite sandwich map on a pure tensor. -/
@[simp]
theorem oppSandwich_tmul (c x y : A) : oppSandwich k c (x ⊗ₜ[k] y) = y * c * x := by
  simp [oppSandwich]

/-- The opposite sandwich map at `c = 1` is the multiplication map after the flip. -/
theorem oppSandwich_one (t : A ⊗[k] A) :
    oppSandwich k (1 : A) t = LinearMap.mul' k A (TensorProduct.comm k A A t) := by
  simp [oppSandwich, sandwich_one]

/-- The opposite sandwich map is additive in the middle element. -/
theorem oppSandwich_add_left (c c' : A) (t : A ⊗[k] A) :
    oppSandwich k (c + c') t = oppSandwich k c t + oppSandwich k c' t := by
  simp [oppSandwich, sandwich_add_left]

/-- The opposite sandwich map at the middle element `0` vanishes. -/
theorem oppSandwich_zero_left (t : A ⊗[k] A) : oppSandwich k (0 : A) t = 0 := by
  simp [oppSandwich, sandwich_zero_left]

/-- `∑ yᵢ c (w xᵢ)` is the opposite sandwich of `c * w`. -/
theorem oppSandwich_tmul_one_mul (c w : A) (t : A ⊗[k] A) :
    oppSandwich k c ((w ⊗ₜ[k] (1 : A)) * t) = oppSandwich k (c * w) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- `∑ (yᵢ w) c xᵢ` is the opposite sandwich of `w * c`. -/
theorem oppSandwich_mul_one_tmul (c w : A) (t : A ⊗[k] A) :
    oppSandwich k c (t * ((1 : A) ⊗ₜ[k] w)) = oppSandwich k (w * c) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

/-- If `e` is central, then `c ↦ ∑ yᵢ c xᵢ` is trace-like. -/
theorem oppSandwich_mul_comm_of_central {e : A ⊗[k] A}
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) (c w : A) :
    oppSandwich k (c * w) e = oppSandwich k (w * c) e := by
  rw [← oppSandwich_tmul_one_mul, he, oppSandwich_mul_one_tmul]

section Matrix

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- For a tensor `e = ∑ xᵢ ⊗ yᵢ` of a matrix algebra with `e * (z ⊗ 1) = (1 ⊗ z) * e` for all
`z`, the product `∑ xᵢ yᵢ` is `card n` times `∑ xᵢ Eₐₐ yᵢ`. -/
theorem mul'_eq_card_nsmul_of_mirrored {e : Matrix n n k ⊗[k] Matrix n n k}
    (he : ∀ z : Matrix n n k, e * (z ⊗ₜ[k] (1 : Matrix n n k)) = ((1 : Matrix n n k) ⊗ₜ[k] z) * e)
    (a : n) :
    LinearMap.mul' k (Matrix n n k) e = Fintype.card n • sandwich k (Matrix.single a a 1) e := by
  rw [← sandwich_one]
  exact apply_one_eq_card_nsmul_of_mul_comm
    (AddMonoidHom.mk' (fun c => sandwich k c e) fun c c' => sandwich_add_left c c' e)
    (fun x y => sandwich_mul_comm_of_mirrored he y x) a

/-- For a central tensor `e = ∑ xᵢ ⊗ yᵢ` of a matrix algebra, the product `∑ yᵢ xᵢ` in the
opposite order is `card n` times `∑ yᵢ Eₐₐ xᵢ`. -/
theorem mul'_comm_eq_card_nsmul_of_central {e : Matrix n n k ⊗[k] Matrix n n k}
    (he : ∀ w : Matrix n n k, (w ⊗ₜ[k] (1 : Matrix n n k)) * e = e * ((1 : Matrix n n k) ⊗ₜ[k] w))
    (a : n) :
    LinearMap.mul' k (Matrix n n k) (TensorProduct.comm k _ _ e) =
      Fintype.card n • oppSandwich k (Matrix.single a a 1) e := by
  rw [← oppSandwich_one]
  exact apply_one_eq_card_nsmul_of_mul_comm
    (AddMonoidHom.mk' (fun c => oppSandwich k c e) fun c c' => oppSandwich_add_left c c' e)
    (fun x y => oppSandwich_mul_comm_of_central he x y) a

/-- In `M₂(ℤ) ⊗ M₂(ℤ)` no tensor with `e * (z ⊗ 1) = (1 ⊗ z) * e` for all `z` has product
`∑ xᵢ yᵢ = 1`. -/
theorem mul'_ne_one_of_mirrored_int {e : Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ}
    (he : ∀ z : Matrix (Fin 2) (Fin 2) ℤ,
      e * (z ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ)) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₜ[ℤ] z) * e) :
    LinearMap.mul' ℤ (Matrix (Fin 2) (Fin 2) ℤ) e ≠ 1 := by
  rw [mul'_eq_card_nsmul_of_mirrored he 0]
  exact fun h => one_ne_two_nsmul_int _ (by simpa using h.symm)

/-- In `M₂(ℤ) ⊗ M₂(ℤ)` no central tensor has opposite product `∑ yᵢ xᵢ = 1`. -/
theorem mul'_comm_ne_one_of_central_int
    {e : Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ}
    (he : ∀ w : Matrix (Fin 2) (Fin 2) ℤ,
      (w ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ)) * e = e * ((1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₜ[ℤ] w)) :
    LinearMap.mul' ℤ (Matrix (Fin 2) (Fin 2) ℤ) (TensorProduct.comm ℤ _ _ e) ≠ 1 := by
  rw [mul'_comm_eq_card_nsmul_of_central he 0]
  exact fun h => one_ne_two_nsmul_int _ (by simpa using h.symm)

end Matrix

end CentralTensor

end Frobenius
