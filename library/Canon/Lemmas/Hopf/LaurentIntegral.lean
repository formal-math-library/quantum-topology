/-
Integrals in and on the bialgebra of Laurent polynomials over a bialgebra.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.SweedlerIntegral
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Integrals of Laurent polynomials over a bialgebra

Let `A` be a bialgebra over `k`. The Laurent polynomials `A[T;T⁻¹]` are a bialgebra, with `T`
group-like. Multiplication by `T` shifts the coefficients, so an integral in `A[T;T⁻¹]` has
shift-invariant coefficients and vanishes: `A[T;T⁻¹]` is unimodular, whatever `A` is. On the
other hand a linear form `φ` on `A` gives the form `φ ∘ coeff₀` on `A[T;T⁻¹]`, which is a left
(right) integral on `A[T;T⁻¹]` exactly as `φ` is one on `A`. So the Laurent polynomials over
Sweedler's Hopf algebra are unimodular and carry a left integral on them that is not a right
integral.

## Main results

* `Hopf.isUnimodular_laurentPolynomial`: `A[T;T⁻¹]` is unimodular.
* `Hopf.not_finite_laurentPolynomial`: `A[T;T⁻¹]` is not a finite module when `k ≠ 0`.
* `Hopf.laurentCoeffZero`: the constant coefficient, a linear map `A[T;T⁻¹] → A`.
* `Hopf.IsLeftIntegralOn.comp_laurentCoeffZero`,
  `Hopf.isRightIntegralOn_of_comp_laurentCoeffZero`, and the same with left and right
  exchanged: integrals on `A` and on `A[T;T⁻¹]`.
* `Hopf.Sweedler.not_isRightIntegralOn_coeffXLin_comp_laurentCoeffZero`: the example.
* `Hopf.Sweedler.not_isLeftIntegralOn_coeffGXLin_comp_laurentCoeffZero`: the mirror example, a
  right integral on them that is not a left integral.
-/

open TensorProduct Coalgebra LaurentPolynomial

namespace Hopf

section Laurent

variable {k A : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]

/-- A Laurent polynomial whose coefficients do not change under the shift of the exponent by
one is zero, since only finitely many of its coefficients are non-zero. -/
lemma laurent_eq_zero_of_coeff_sub_one {p : A[T;T⁻¹]} (h : ∀ n : ℤ, p.coeff n = p.coeff (n - 1)) :
    p = 0 := by
  have hconst : ∀ n : ℤ, p.coeff n = p.coeff 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [h, add_sub_cancel_right, ih]
    | pred i ih => rw [← ih, h (-(i : ℤ))]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset p.coeff.support
  have h0 : p.coeff 0 = 0 := by
    rw [← hconst m]
    simpa using hm
  ext n
  rw [hconst n, h0]
  simp

/-- The only left integral in the Laurent polynomials over a bialgebra is zero. -/
lemma IsLeftIntegral.laurent_eq_zero {Λ : A[T;T⁻¹]} (h : IsLeftIntegral k Λ) : Λ = 0 := by
  apply laurent_eq_zero_of_coeff_sub_one
  intro n
  have h1 := congrArg (fun p : A[T;T⁻¹] => p.coeff n) (h (T 1))
  simp only [counit_T, one_smul] at h1
  rw [← h1]
  simp [T, -single_eq_C_mul_T, sub_eq_neg_add]

/-- The only right integral in the Laurent polynomials over a bialgebra is zero. -/
lemma IsRightIntegral.laurent_eq_zero {Λ : A[T;T⁻¹]} (h : IsRightIntegral k Λ) : Λ = 0 := by
  apply laurent_eq_zero_of_coeff_sub_one
  intro n
  have h1 := congrArg (fun p : A[T;T⁻¹] => p.coeff n) (h (T 1))
  simp only [counit_T, one_smul] at h1
  rw [← h1]
  simp [T, -single_eq_C_mul_T, sub_eq_add_neg]

/-- The Laurent polynomials over any bialgebra are unimodular: zero is their only left
integral and their only right integral. -/
theorem isUnimodular_laurentPolynomial : IsUnimodular k A[T;T⁻¹] := by
  intro Λ
  constructor
  · intro h
    rw [h.laurent_eq_zero]
    intro x
    simp
  · intro h
    rw [h.laurent_eq_zero]
    intro x
    simp

/-- The Laurent polynomials over a bialgebra over a nontrivial ring are not a finite module:
they are the finitely supported functions on the integers with values in the bialgebra, which is
not zero as its counit sends `1` to `1`. -/
theorem not_finite_laurentPolynomial [Nontrivial k] : ¬ Module.Finite k A[T;T⁻¹] := by
  intro h
  have hA : Nontrivial A :=
    ⟨⟨1, 0, fun h10 => one_ne_zero (α := k) (by simpa using congrArg (counit (R := k)) h10)⟩⟩
  have h1 : Module.Finite k (ℤ →₀ A) :=
    Module.Finite.equiv (AddMonoidAlgebra.coeffLinearEquiv k (S := A) (M := ℤ))
  rw [Module.finite_finsupp_iff] at h1
  rcases h1 with h1 | h1 | h1
  · exact h1.false 0
  · exact not_subsingleton A h1
  · exact @not_finite ℤ _ h1.2

/-- The constant coefficient of a Laurent polynomial, as a linear map. -/
noncomputable def laurentCoeffZero : A[T;T⁻¹] →ₗ[k] A :=
  Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The map `laurentCoeffZero` sends a Laurent polynomial to its coefficient of degree `0`. -/
@[simp] lemma laurentCoeffZero_apply (p : A[T;T⁻¹]) : laurentCoeffZero (k := k) p = p.coeff 0 :=
  rfl

/-- The constant coefficient of a monomial `a T^n`: a form `φ` on `A` followed on it gives `φ`
for `n = 0` and zero otherwise. -/
lemma comp_laurentCoeffZero_comp_lsingle (φ : A →ₗ[k] k) (n : ℤ) :
    (φ ∘ₗ laurentCoeffZero) ∘ₗ AddMonoidAlgebra.lsingle (R := k) n = if n = 0 then φ else 0 := by
  ext a
  by_cases hn : n = 0 <;> simp [hn, AddMonoidAlgebra.lsingle_apply, -single_eq_C_mul_T]

variable {B : Type*} [AddCommMonoid B] [Module k B]

/-- Contracting the second leg after a linear map on the first leg. -/
lemma rid_map_apply (g : A →ₗ[k] B) (φ : A →ₗ[k] k) (t : A ⊗[k] A) :
    TensorProduct.rid k B (TensorProduct.map g φ t) =
      g (TensorProduct.rid k A (φ.lTensor A t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Contracting the first leg after a linear map on the second leg. -/
lemma lid_map_apply (g : A →ₗ[k] B) (φ : A →ₗ[k] k) (t : A ⊗[k] A) :
    TensorProduct.lid k B (TensorProduct.map φ g t) =
      g (TensorProduct.lid k A (φ.rTensor A t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A left integral on `A`, applied to the constant coefficient, is a left integral on the
Laurent polynomials `A[T;T⁻¹]`. -/
theorem IsLeftIntegralOn.comp_laurentCoeffZero {φ : A →ₗ[k] k} (h : IsLeftIntegralOn k φ) :
    IsLeftIntegralOn k (φ ∘ₗ laurentCoeffZero : A[T;T⁻¹] →ₗ[k] k) := by
  have key : (TensorProduct.rid k A[T;T⁻¹]).toLinearMap ∘ₗ
      (φ ∘ₗ laurentCoeffZero : A[T;T⁻¹] →ₗ[k] k).lTensor A[T;T⁻¹] ∘ₗ comul =
        (φ ∘ₗ laurentCoeffZero : A[T;T⁻¹] →ₗ[k] k).smulRight (1 : A[T;T⁻¹]) := by
    refine AddMonoidAlgebra.lhom_ext' fun n => LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.comul_single, LinearMap.lTensor_def, TensorProduct.map_map,
      LinearMap.id_comp, LinearMap.smulRight_apply]
    rw [comp_laurentCoeffZero_comp_lsingle]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, rid_map_apply, h a, map_smul, AddMonoidAlgebra.lsingle_apply,
        ← AddMonoidAlgebra.one_def]
      simp [-single_eq_C_mul_T]
    · rw [if_neg hn, TensorProduct.map_zero_right]
      simp [-single_eq_C_mul_T, hn]
  exact fun x => LinearMap.congr_fun key x

/-- If a form on `A`, applied to the constant coefficient, is a right integral on the Laurent
polynomials `A[T;T⁻¹]`, then it is a right integral on `A`. -/
theorem isRightIntegralOn_of_comp_laurentCoeffZero {φ : A →ₗ[k] k}
    (h : IsRightIntegralOn k (φ ∘ₗ laurentCoeffZero : A[T;T⁻¹] →ₗ[k] k)) :
    IsRightIntegralOn k φ := by
  intro a
  have h1 := congrArg (laurentCoeffZero (k := k)) (h (AddMonoidAlgebra.single 0 a))
  simp only [AddMonoidAlgebra.comul_single, LinearMap.rTensor_def, TensorProduct.map_map,
    LinearMap.id_comp] at h1
  rw [comp_laurentCoeffZero_comp_lsingle, if_pos rfl, lid_map_apply] at h1
  simp only [AddMonoidAlgebra.lsingle_apply, laurentCoeffZero_apply, LinearMap.comp_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply] at h1
  rw [h1]
  congr 1
  simp [AddMonoidAlgebra.one_def, -single_eq_C_mul_T]

/-- A right integral on `A`, applied to the constant coefficient, is a right integral on the
Laurent polynomials `A[T;T⁻¹]`. -/
theorem IsRightIntegralOn.comp_laurentCoeffZero {φ : A →ₗ[k] k} (h : IsRightIntegralOn k φ) :
    IsRightIntegralOn k (φ ∘ₗ laurentCoeffZero : A[T;T⁻¹] →ₗ[k] k) := by
  have key : (TensorProduct.lid k A[T;T⁻¹]).toLinearMap ∘ₗ
      (φ ∘ₗ laurentCoeffZero : A[T;T⁻¹] →ₗ[k] k).rTensor A[T;T⁻¹] ∘ₗ comul =
        (φ ∘ₗ laurentCoeffZero : A[T;T⁻¹] →ₗ[k] k).smulRight (1 : A[T;T⁻¹]) := by
    refine AddMonoidAlgebra.lhom_ext' fun n => LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AddMonoidAlgebra.lsingle_apply,
      AddMonoidAlgebra.comul_single, LinearMap.rTensor_def, TensorProduct.map_map,
      LinearMap.id_comp, LinearMap.smulRight_apply]
    rw [comp_laurentCoeffZero_comp_lsingle]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, lid_map_apply, h a, map_smul, AddMonoidAlgebra.lsingle_apply,
        ← AddMonoidAlgebra.one_def]
      simp [-single_eq_C_mul_T]
    · rw [if_neg hn, TensorProduct.map_zero_left]
      simp [-single_eq_C_mul_T, hn]
  exact fun x => LinearMap.congr_fun key x

/-- If a form on `A`, applied to the constant coefficient, is a left integral on the Laurent
polynomials `A[T;T⁻¹]`, then it is a left integral on `A`. -/
theorem isLeftIntegralOn_of_comp_laurentCoeffZero {φ : A →ₗ[k] k}
    (h : IsLeftIntegralOn k (φ ∘ₗ laurentCoeffZero : A[T;T⁻¹] →ₗ[k] k)) :
    IsLeftIntegralOn k φ := by
  intro a
  have h1 := congrArg (laurentCoeffZero (k := k)) (h (AddMonoidAlgebra.single 0 a))
  simp only [AddMonoidAlgebra.comul_single, LinearMap.lTensor_def, TensorProduct.map_map,
    LinearMap.id_comp] at h1
  rw [comp_laurentCoeffZero_comp_lsingle, if_pos rfl, rid_map_apply] at h1
  simp only [AddMonoidAlgebra.lsingle_apply, laurentCoeffZero_apply, LinearMap.comp_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply] at h1
  rw [h1]
  congr 1
  simp [AddMonoidAlgebra.one_def, -single_eq_C_mul_T]

end Laurent

namespace Sweedler

variable {k : Type*} [CommRing k]

/-- On the Laurent polynomials over Sweedler's Hopf algebra, which are unimodular, the
coordinate along `x` of the constant coefficient is a left integral. -/
theorem isLeftIntegralOn_coeffXLin_comp_laurentCoeffZero :
    IsLeftIntegralOn k
      ((coeffXLin : Sweedler k →ₗ[k] k) ∘ₗ laurentCoeffZero : (Sweedler k)[T;T⁻¹] →ₗ[k] k) :=
  IsLeftIntegralOn.comp_laurentCoeffZero rid_lTensor_coeffXLin_comul

/-- Over a non-trivial ring that left integral is not a right integral on the Laurent
polynomials over Sweedler's Hopf algebra. -/
theorem not_isRightIntegralOn_coeffXLin_comp_laurentCoeffZero [Nontrivial k] :
    ¬ IsRightIntegralOn k
      ((coeffXLin : Sweedler k →ₗ[k] k) ∘ₗ laurentCoeffZero : (Sweedler k)[T;T⁻¹] →ₗ[k] k) :=
  fun h => lid_rTensor_coeffXLin_comul_x_ne one_ne_zero
    (isRightIntegralOn_of_comp_laurentCoeffZero h x)

/-- On the Laurent polynomials over Sweedler's Hopf algebra the coordinate along `g * x` of the
constant coefficient is a right integral. -/
theorem isRightIntegralOn_coeffGXLin_comp_laurentCoeffZero :
    IsRightIntegralOn k
      ((coeffGXLin : Sweedler k →ₗ[k] k) ∘ₗ laurentCoeffZero : (Sweedler k)[T;T⁻¹] →ₗ[k] k) :=
  IsRightIntegralOn.comp_laurentCoeffZero lid_rTensor_coeffGXLin_comul

/-- Over a non-trivial ring that right integral is not a left integral on the Laurent
polynomials over Sweedler's Hopf algebra. -/
theorem not_isLeftIntegralOn_coeffGXLin_comp_laurentCoeffZero [Nontrivial k] :
    ¬ IsLeftIntegralOn k
      ((coeffGXLin : Sweedler k →ₗ[k] k) ∘ₗ laurentCoeffZero : (Sweedler k)[T;T⁻¹] →ₗ[k] k) := by
  intro h
  have h1 := congrArg coeffG (isLeftIntegralOn_of_comp_laurentCoeffZero h gx)
  simp at h1

end Sweedler

end Hopf
