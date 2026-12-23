/-
Differentials of polynomial functions on a vector space.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PolynomialMap
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Differentials of polynomial functions

The differential of a polynomial function `P` at `v` sends `w` to the coefficient of `t` in
`P (v + t w)`.  It is a polynomial map, and it obeys the chain rule for the points of the space with
values in an algebra and for the derivations of this algebra.

## Main definitions

* `FurtherTheory.KostantSection.differential P v`: the differential.

## Main results

* `FurtherTheory.KostantSection.differential_eq`: its uniqueness.
* `FurtherTheory.KostantSection.exists_chainRule`: the chain rule.
-/

open Module Polynomial TensorProduct

namespace FurtherTheory.KostantSection

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The values of `D` are the coefficients of `t` in the polynomials `P (v + t w)`. -/
def IsDifferential (P : V → k) (D : V → Dual k V) : Prop :=
  ∀ v w, ∃ p : k[X], (∀ t, p.eval t = P (v + t • w)) ∧ p.coeff 1 = D v w

open Classical in
/-- The differential of a polynomial function, and zero for other functions. -/
noncomputable def differential (P : V → k) : V → Dual k V :=
  if h : ∃ D, IsDifferential P D then h.choose else 0

/-- The differential of a linear form. -/
theorem isDifferential_linear (l : Dual k V) : IsDifferential l fun _ ↦ l := fun v w ↦
  ⟨C (l v) + C (l w) * X, fun t ↦ by
    rw [eval_add, eval_C, eval_mul, eval_C, eval_X, map_add, map_smul, smul_eq_mul, mul_comm], by
    rw [coeff_add, coeff_C_mul_X, coeff_C_of_ne_zero one_ne_zero, zero_add, if_pos rfl]⟩

/-- The differential of a constant. -/
theorem isDifferential_const (r : k) : IsDifferential (fun _ : V ↦ r) 0 := fun v w ↦
  ⟨C r, fun t ↦ by simp, by simp⟩

variable {P P' : V → k} {D D' : V → Dual k V}

/-- The differential of a sum. -/
theorem IsDifferential.add (h : IsDifferential P D) (h' : IsDifferential P' D') :
    IsDifferential (P + P') (D + D') := fun v w ↦ by
  obtain ⟨p, hp, hp1⟩ := h v w
  obtain ⟨q, hq, hq1⟩ := h' v w
  exact ⟨p + q, fun t ↦ by simp [hp, hq], by simp [hp1, hq1]⟩

/-- The differential of a product. -/
theorem IsDifferential.mul (h : IsDifferential P D) (h' : IsDifferential P' D') :
    IsDifferential (P * P') fun v ↦ P v • D' v + P' v • D v := fun v w ↦ by
  obtain ⟨p, hp, hp1⟩ := h v w
  obtain ⟨q, hq, hq1⟩ := h' v w
  refine ⟨p * q, fun t ↦ by simp [hp, hq], ?_⟩
  have hp0 : p.coeff 0 = P v := by rw [coeff_zero_eq_eval_zero, hp, zero_smul, add_zero]
  have hq0 : q.coeff 0 = P' v := by rw [coeff_zero_eq_eval_zero, hq, zero_smul, add_zero]
  rw [mul_coeff_one, hp0, hq0, hp1, hq1, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (D v w)]

variable [Infinite k]

/-- The differential is unique. -/
theorem IsDifferential.unique (h : IsDifferential P D) (h' : IsDifferential P D') : D = D' :=
  funext fun v ↦ LinearMap.ext fun w ↦ by
    obtain ⟨p, hp, hp1⟩ := h v w
    obtain ⟨q, hq, hq1⟩ := h' v w
    rw [← hp1, ← hq1, Polynomial.funext fun t ↦ (hp t).trans (hq t).symm]

/-- The differential is what is called so. -/
theorem differential_eq (h : IsDifferential P D) : differential P = D := by
  have h' : ∃ D, IsDifferential P D := ⟨D, h⟩
  rw [differential, dif_pos h']
  exact h'.choose_spec.unique h

/-- Polynomial functions have differentials. -/
theorem isDifferential_differential (hP : P ∈ polynomialFunctions k V) :
    IsDifferential P (differential P) := by
  have h : ∃ D, IsDifferential P D := by
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      obtain ⟨l, rfl⟩ := hP
      exact ⟨_, isDifferential_linear l⟩
    | algebraMap r => exact ⟨_, isDifferential_const r⟩
    | add P Q _ _ hP hQ => exact ⟨_, hP.choose_spec.add hQ.choose_spec⟩
    | mul P Q _ _ hP hQ => exact ⟨_, hP.choose_spec.mul hQ.choose_spec⟩
  rw [differential_eq h.choose_spec]
  exact h.choose_spec

/-- Induction over polynomial functions together with their differentials. -/
theorem differential_induction {p : (V → k) → (V → Dual k V) → Prop}
    (linear : ∀ l : Dual k V, p l fun _ ↦ l) (const : ∀ r : k, p (fun _ ↦ r) 0)
    (add : ∀ P D P' D', p P D → p P' D' → p (P + P') (D + D'))
    (mul : ∀ P D P' D', p P D → p P' D' → p (P * P') fun v ↦ P v • D' v + P' v • D v)
    (hP : P ∈ polynomialFunctions k V) : p P (differential P) := by
  induction hP using Algebra.adjoin_induction with
  | mem P hP =>
    obtain ⟨l, rfl⟩ := hP
    rw [differential_eq (isDifferential_linear l)]
    exact linear l
  | algebraMap r =>
    rw [show algebraMap k (V → k) r = fun _ ↦ r from rfl, differential_eq (isDifferential_const r)]
    exact const r
  | add P Q hP' hQ' hP hQ =>
    rw [differential_eq ((isDifferential_differential hP').add (isDifferential_differential hQ'))]
    exact add _ _ _ _ hP hQ
  | mul P Q hP' hQ' hP hQ =>
    rw [differential_eq ((isDifferential_differential hP').mul (isDifferential_differential hQ'))]
    exact mul _ _ _ _ hP hQ

/-- The differential is polynomial in the point. -/
theorem isPolynomialMap_differential (hP : P ∈ polynomialFunctions k V) :
    IsPolynomialMap k (differential P) := by
  refine (differential_induction (p := fun P D ↦ P ∈ polynomialFunctions k V ∧ IsPolynomialMap k D)
    (fun l ↦ ⟨Algebra.subset_adjoin ⟨l, rfl⟩, isPolynomialMap_const l⟩)
    (fun r ↦ ⟨algebraMap_mem (polynomialFunctions k V) r, isPolynomialMap_const 0⟩)
    (fun P D P' D' h h' ↦ ⟨add_mem h.1 h'.1, h.2.add h'.2⟩)
    (fun P D P' D' h h' ↦ ⟨mul_mem h.1 h'.1, fun l ↦ ?_⟩) hP).2
  simp only [map_add, map_smul, smul_eq_mul]
  exact add_mem (mul_mem h.1 (h'.2 l)) (mul_mem h'.1 (h.2 l))

/-- **The chain rule.** A polynomial function `P` sends a point `y` with values in an algebra `A` to
an element of `A`, on which a derivation of `A` is the differential of `P`. -/
theorem exists_chainRule {A : Type*} [CommRing A] [Algebra k A] (hP : P ∈ polynomialFunctions k V)
    (y : V ⊗[k] A) : ∃ a : A, ∀ φ : A →ₐ[k] k,
      φ a = P (TensorProduct.rid k V (φ.toLinearMap.lTensor V y)) ∧
      ∀ x : A →ₗ[k] k, (∀ a b, x (a * b) = φ a * x b + x a * φ b) →
        x a = differential P (TensorProduct.rid k V (φ.toLinearMap.lTensor V y))
          (TensorProduct.rid k V (x.lTensor V y)) := by
  refine differential_induction (p := fun P D ↦ ∃ a : A, ∀ φ : A →ₐ[k] k,
      φ a = P (TensorProduct.rid k V (φ.toLinearMap.lTensor V y)) ∧
      ∀ x : A →ₗ[k] k, (∀ a b, x (a * b) = φ a * x b + x a * φ b) →
        x a = D (TensorProduct.rid k V (φ.toLinearMap.lTensor V y))
          (TensorProduct.rid k V (x.lTensor V y))) (fun l ↦ ?_) (fun r ↦ ?_) ?_ ?_ hP
  · have h : ∀ x : A →ₗ[k] k, x (TensorProduct.lid k A (l.rTensor A y)) =
        l (TensorProduct.rid k V (x.lTensor V y)) := fun x ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul v a => simp [mul_comm]
    exact ⟨_, fun φ ↦ ⟨h φ.toLinearMap, fun x _ ↦ h x⟩⟩
  · refine ⟨algebraMap k A r, fun φ ↦ ⟨φ.commutes r, fun x hx ↦ ?_⟩⟩
    have h1 := hx 1 1
    rw [map_one, mul_one, one_mul, mul_one, left_eq_add] at h1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    rfl
  · rintro P D P' D' ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun φ ↦ ⟨by rw [map_add, (ha φ).1, (hb φ).1]; rfl, fun x hx ↦ by
      rw [map_add, (ha φ).2 x hx, (hb φ).2 x hx]; rfl⟩⟩
  · rintro P D P' D' ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, fun φ ↦ ⟨by rw [map_mul, (ha φ).1, (hb φ).1]; rfl, fun x hx ↦ ?_⟩⟩
    rw [hx, (ha φ).2 x hx, (hb φ).2 x hx, (ha φ).1, (hb φ).1, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (D _ _)]

end FurtherTheory.KostantSection
