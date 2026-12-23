/-
Basic properties of integrals in and on bialgebras and Hopf algebras.
-/
import Canon.Hopf.Adjoint
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.GroupSum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Lemmas on integrals

* The integrals in a bialgebra are closed under sums and scalar multiples; the left ones are
  closed under right multiplication, the right ones under left multiplication.
* A left integral `Λ` satisfies `Λ * Λ = ε Λ • Λ`.
* A bijective antipode exchanges left and right integrals, in and on the Hopf algebra.
* A linear form is a left integral on `A` exactly when it is a left integral in the
  convolution algebra of linear forms (for `A` projective over the base ring).
* In the group algebra of a finite group the integrals are the multiples of the sum of the
  group; in that of an infinite group there is none but zero. On any group algebra the
  integrals are the linear forms vanishing on all group elements but the unit.
* Commutative bialgebras and group algebras are unimodular; commutative and cocommutative Hopf
  algebras are involutory.
* An ad-invariant linear form `f` on a Hopf algebra satisfies `f (a * b) = f (b * S² a)`, the
  property that singles out the integrals on unimodular Hopf algebras; ad-invariance is kept
  under translation by a central element.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Hopf

section Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- Zero is a left integral. -/
theorem isLeftIntegral_zero : IsLeftIntegral R (0 : A) := fun x => by simp

/-- Zero is a right integral. -/
theorem isRightIntegral_zero : IsRightIntegral R (0 : A) := fun x => by simp

/-- The sum of two left integrals is a left integral. -/
theorem IsLeftIntegral.add {Λ Λ' : A} (h : IsLeftIntegral R Λ) (h' : IsLeftIntegral R Λ') :
    IsLeftIntegral R (Λ + Λ') := fun x => by rw [mul_add, h x, h' x, smul_add]

/-- A scalar multiple of a left integral is a left integral. -/
theorem IsLeftIntegral.smul {Λ : A} (h : IsLeftIntegral R Λ) (c : R) :
    IsLeftIntegral R (c • Λ) := fun x => by rw [mul_smul_comm, h x, smul_comm]

/-- The left integrals are stable under right multiplication. -/
theorem IsLeftIntegral.mul_right {Λ : A} (h : IsLeftIntegral R Λ) (y : A) :
    IsLeftIntegral R (Λ * y) := fun x => by rw [← mul_assoc, h x, smul_mul_assoc]

/-- The square of a left integral `Λ` is `ε Λ • Λ`. -/
theorem IsLeftIntegral.mul_self {Λ : A} (h : IsLeftIntegral R Λ) :
    Λ * Λ = counit (R := R) Λ • Λ := h Λ

/-- The sum of two right integrals is a right integral. -/
theorem IsRightIntegral.add {Λ Λ' : A} (h : IsRightIntegral R Λ) (h' : IsRightIntegral R Λ') :
    IsRightIntegral R (Λ + Λ') := fun x => by rw [add_mul, h x, h' x, smul_add]

/-- A scalar multiple of a right integral is a right integral. -/
theorem IsRightIntegral.smul {Λ : A} (h : IsRightIntegral R Λ) (c : R) :
    IsRightIntegral R (c • Λ) := fun x => by rw [smul_mul_assoc, h x, smul_comm]

/-- The right integrals are stable under left multiplication. -/
theorem IsRightIntegral.mul_left {Λ : A} (h : IsRightIntegral R Λ) (y : A) :
    IsRightIntegral R (y * Λ) := fun x => by rw [mul_assoc, h x, mul_smul_comm]

/-- The square of a right integral `Λ` is `ε Λ • Λ`. -/
theorem IsRightIntegral.mul_self {Λ : A} (h : IsRightIntegral R Λ) :
    Λ * Λ = counit (R := R) Λ • Λ := h Λ

/-- A left integral and a right integral, both of counit `1`, are equal. -/
theorem IsLeftIntegral.eq_of_counit_eq_one {Λ Λ' : A} (h : IsLeftIntegral R Λ)
    (h' : IsRightIntegral R Λ') (h1 : counit (R := R) Λ = 1) (h1' : counit (R := R) Λ' = 1) :
    Λ = Λ' := by
  have e1 := h Λ'
  have e2 := h' Λ
  rw [h1', one_smul] at e1
  rw [h1, one_smul] at e2
  rw [← e1, e2]

/-- If a right integral has counit `1`, every left integral is a multiple of it. -/
theorem IsLeftIntegral.eq_smul_of_counit_eq_one {Λ Λ' : A} (h : IsLeftIntegral R Λ)
    (h' : IsRightIntegral R Λ') (h1' : counit (R := R) Λ' = 1) :
    Λ = counit (R := R) Λ • Λ' := by
  have e1 := h Λ'
  have e2 := h' Λ
  rw [h1', one_smul] at e1
  exact e1.symm.trans e2

/-- If a left integral has counit `1`, every right integral is a multiple of it. -/
theorem IsRightIntegral.eq_smul_of_counit_eq_one {Λ Λ' : A} (h : IsRightIntegral R Λ)
    (h' : IsLeftIntegral R Λ') (h1' : counit (R := R) Λ' = 1) :
    Λ = counit (R := R) Λ • Λ' := by
  have e1 := h Λ'
  have e2 := h' Λ
  rw [h1', one_smul] at e1
  exact e1.symm.trans e2

/-- A bialgebra with a left integral and a right integral of counit `1` is unimodular: this is
the case of semisimple Hopf algebras. -/
theorem isUnimodular_of_counit_eq_one {Λ Λ' : A} (h : IsLeftIntegral R Λ)
    (h' : IsRightIntegral R Λ') (h1 : counit (R := R) Λ = 1) (h1' : counit (R := R) Λ' = 1) :
    IsUnimodular R A := by
  have e := h.eq_of_counit_eq_one h' h1 h1'
  intro Λ''
  constructor
  · intro h''
    rw [h''.eq_smul_of_counit_eq_one h' h1']
    exact h'.smul _
  · intro h''
    rw [h''.eq_smul_of_counit_eq_one h h1]
    exact h.smul _

/-- `(id ⊗ φ) (Δ x)` in Sweedler form: if `Δ x = ∑ lᵢ ⊗ rᵢ` it is `∑ φ(rᵢ) lᵢ`. -/
theorem rid_lTensor_comul_eq_sum {ι : Type*} (φ : A →ₗ[R] R) {x : A} (s : Finset ι)
    (l r : ι → A) (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) :
    TensorProduct.rid R A (φ.lTensor A (comul x)) = ∑ i ∈ s, φ (r i) • l i := by
  rw [← h]
  simp

/-- `(φ ⊗ id) (Δ x)` in Sweedler form: if `Δ x = ∑ lᵢ ⊗ rᵢ` it is `∑ φ(lᵢ) rᵢ`. -/
theorem lid_rTensor_comul_eq_sum {ι : Type*} (φ : A →ₗ[R] R) {x : A} (s : Finset ι)
    (l r : ι → A) (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) :
    TensorProduct.lid R A (φ.rTensor A (comul x)) = ∑ i ∈ s, φ (l i) • r i := by
  rw [← h]
  simp

/-- A left integral on `A` in Sweedler form: if `Δ x = ∑ lᵢ ⊗ rᵢ` then `∑ φ(rᵢ) lᵢ = φ(x) 1`. -/
theorem IsLeftIntegralOn.sum_comul {ι : Type*} {φ : A →ₗ[R] R} (hφ : IsLeftIntegralOn R φ)
    {x : A} (s : Finset ι) (l r : ι → A) (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) :
    ∑ i ∈ s, φ (r i) • l i = φ x • (1 : A) := by
  rw [← rid_lTensor_comul_eq_sum φ s l r h, hφ x]

/-- A right integral on `A` in Sweedler form: if `Δ x = ∑ lᵢ ⊗ rᵢ` then
`∑ φ(lᵢ) rᵢ = φ(x) 1`. -/
theorem IsRightIntegralOn.sum_comul {ι : Type*} {φ : A →ₗ[R] R} (hφ : IsRightIntegralOn R φ)
    {x : A} (s : Finset ι) (l r : ι → A) (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul x) :
    ∑ i ∈ s, φ (l i) • r i = φ x • (1 : A) := by
  rw [← lid_rTensor_comul_eq_sum φ s l r h, hφ x]

/-- Zero is a left integral on `A`. -/
theorem isLeftIntegralOn_zero : IsLeftIntegralOn R (0 : A →ₗ[R] R) := fun x => by simp

/-- Zero is a right integral on `A`. -/
theorem isRightIntegralOn_zero : IsRightIntegralOn R (0 : A →ₗ[R] R) := fun x => by simp

/-- The sum of two left integrals on `A` is a left integral on `A`. -/
theorem IsLeftIntegralOn.add {φ ψ : A →ₗ[R] R} (h : IsLeftIntegralOn R φ)
    (h' : IsLeftIntegralOn R ψ) : IsLeftIntegralOn R (φ + ψ) := fun x => by
  rw [LinearMap.lTensor_add, LinearMap.add_apply, map_add, h x, h' x, LinearMap.add_apply,
    add_smul]

/-- A scalar multiple of a left integral on `A` is a left integral on `A`. -/
theorem IsLeftIntegralOn.smul {φ : A →ₗ[R] R} (h : IsLeftIntegralOn R φ) (c : R) :
    IsLeftIntegralOn R (c • φ) := fun x => by
  rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, h x, LinearMap.smul_apply,
    smul_eq_mul, mul_smul]

/-- The sum of two right integrals on `A` is a right integral on `A`. -/
theorem IsRightIntegralOn.add {φ ψ : A →ₗ[R] R} (h : IsRightIntegralOn R φ)
    (h' : IsRightIntegralOn R ψ) : IsRightIntegralOn R (φ + ψ) := fun x => by
  rw [LinearMap.rTensor_add, LinearMap.add_apply, map_add, h x, h' x, LinearMap.add_apply,
    add_smul]

/-- A scalar multiple of a right integral on `A` is a right integral on `A`. -/
theorem IsRightIntegralOn.smul {φ : A →ₗ[R] R} (h : IsRightIntegralOn R φ) (c : R) :
    IsRightIntegralOn R (c • φ) := fun x => by
  rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, h x, LinearMap.smul_apply,
    smul_eq_mul, mul_smul]

/-- A left integral on `A` is a left integral in the convolution algebra of linear forms:
`ψ * φ = ψ 1 • φ`. -/
theorem IsLeftIntegralOn.convMul {φ : A →ₗ[R] R} (h : IsLeftIntegralOn R φ) (ψ : A →ₗ[R] R) :
    toConv ψ * toConv φ = ψ 1 • toConv φ := by
  ext x
  rw [(ℛ R x).convMul_apply]
  have := congrArg ψ (h.sum_comul _ _ _ (ℛ R x).eq)
  simp only [map_sum, map_smul, smul_eq_mul] at this
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  simpa [mul_comm] using this

/-- A right integral on `A` is a right integral in the convolution algebra of linear forms:
`φ * ψ = ψ 1 • φ`. -/
theorem IsRightIntegralOn.convMul {φ : A →ₗ[R] R} (h : IsRightIntegralOn R φ) (ψ : A →ₗ[R] R) :
    toConv φ * toConv ψ = ψ 1 • toConv φ := by
  ext x
  rw [(ℛ R x).convMul_apply]
  have := congrArg ψ (h.sum_comul _ _ _ (ℛ R x).eq)
  simp only [map_sum, map_smul, smul_eq_mul] at this
  simpa [mul_comm] using this

/-- On a bialgebra that is projective as a module, the left integrals on `A` are exactly the
left integrals in the convolution algebra of linear forms (the dual algebra), whose counit is
evaluation at `1`. -/
theorem isLeftIntegralOn_iff_convMul [Module.Projective R A] (φ : A →ₗ[R] R) :
    IsLeftIntegralOn R φ ↔ ∀ ψ : A →ₗ[R] R, toConv ψ * toConv φ = ψ 1 • toConv φ := by
  refine ⟨fun h ψ => h.convMul ψ, fun h x => ?_⟩
  apply Module.eval_apply_injective R
  ext ψ
  have := congrArg (fun f => f x) (h ψ)
  rw [(ℛ R x).convMul_apply] at this
  rw [rid_lTensor_comul_eq_sum φ _ _ _ (ℛ R x).eq]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Dual.eval_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  simpa [mul_comm] using this

/-- On a bialgebra that is projective as a module, the right integrals on `A` are exactly the
right integrals in the convolution algebra of linear forms (the dual algebra). -/
theorem isRightIntegralOn_iff_convMul [Module.Projective R A] (φ : A →ₗ[R] R) :
    IsRightIntegralOn R φ ↔ ∀ ψ : A →ₗ[R] R, toConv φ * toConv ψ = ψ 1 • toConv φ := by
  refine ⟨fun h ψ => h.convMul ψ, fun h x => ?_⟩
  apply Module.eval_apply_injective R
  ext ψ
  have := congrArg (fun f => f x) (h ψ)
  rw [(ℛ R x).convMul_apply] at this
  rw [lid_rTensor_comul_eq_sum φ _ _ _ (ℛ R x).eq]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Dual.eval_apply, smul_eq_mul]
  simpa [mul_comm] using this

end Bialgebra

section Commutative

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Bialgebra R A]

/-- A commutative bialgebra is unimodular. -/
theorem isUnimodular_of_comm : IsUnimodular R A := fun Λ =>
  ⟨fun h x => by rw [mul_comm, h x], fun h x => by rw [mul_comm, h x]⟩

end Commutative

section HopfAlgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A surjective antipode sends left integrals to right integrals. -/
theorem IsLeftIntegral.antipode {Λ : A} (h : IsLeftIntegral R Λ)
    (hS : Function.Surjective (antipode R (A := A))) :
    IsRightIntegral R (antipode R Λ) := fun x => by
  obtain ⟨y, rfl⟩ := hS x
  rw [← antipode_mul_antidistrib, h y, map_smul, counit_antipode]

/-- A surjective antipode sends right integrals to left integrals. -/
theorem IsRightIntegral.antipode {Λ : A} (h : IsRightIntegral R Λ)
    (hS : Function.Surjective (antipode R (A := A))) :
    IsLeftIntegral R (antipode R Λ) := fun x => by
  obtain ⟨y, rfl⟩ := hS x
  rw [← antipode_mul_antidistrib, h y, map_smul, counit_antipode]

/-- Composition with an injective antipode sends left integrals on `A` to right integrals on
`A`. -/
theorem IsLeftIntegralOn.comp_antipode {φ : A →ₗ[R] R} (h : IsLeftIntegralOn R φ)
    (hS : Function.Injective (antipode R (A := A))) :
    IsRightIntegralOn R (φ ∘ₗ antipode R) := fun x => by
  apply hS
  rw [lid_rTensor_comul_eq_sum _ _ _ _ (ℛ R x).eq]
  have h1 := h (antipode R x)
  rw [comul_antipode_eq_sum _ _ _ (ℛ R x).eq.symm] at h1
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
  simp only [map_sum, map_smul, LinearMap.comp_apply, antipode_one]
  exact h1

/-- Composition with an injective antipode sends right integrals on `A` to left integrals on
`A`. -/
theorem IsRightIntegralOn.comp_antipode {φ : A →ₗ[R] R} (h : IsRightIntegralOn R φ)
    (hS : Function.Injective (antipode R (A := A))) :
    IsLeftIntegralOn R (φ ∘ₗ antipode R) := fun x => by
  apply hS
  rw [rid_lTensor_comul_eq_sum _ _ _ _ (ℛ R x).eq]
  have h1 := h (antipode R x)
  rw [comul_antipode_eq_sum _ _ _ (ℛ R x).eq.symm] at h1
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
  simp only [map_sum, map_smul, LinearMap.comp_apply, antipode_one]
  exact h1

/-- A commutative Hopf algebra is involutory. -/
theorem isInvolutory_of_comm {A : Type*} [CommSemiring A] [HopfAlgebra R A] :
    IsInvolutory R A := antipode_antipode_of_comm

/-- A cocommutative Hopf algebra is involutory. -/
theorem isInvolutory_of_cocomm [IsCocomm R A] : IsInvolutory R A := antipode_antipode_of_cocomm

/-- The antipode of an involutory Hopf algebra is bijective. -/
theorem IsInvolutory.bijective (h : IsInvolutory R A) :
    Function.Bijective (antipode R (A := A)) :=
  Function.Involutive.bijective h

end HopfAlgebra

section GroupAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

/-- The sum of a finite group is a left integral in its group algebra. -/
theorem isLeftIntegral_groupSum [Fintype G] : IsLeftIntegral R (groupSum R G) := mul_groupSum

/-- The sum of a finite group is a right integral in its group algebra. -/
theorem isRightIntegral_groupSum [Fintype G] : IsRightIntegral R (groupSum R G) := groupSum_mul

/-- The left integrals in the group algebra of a finite group are the multiples of the sum of
the group. -/
theorem isLeftIntegral_groupAlgebra_iff [Fintype G] (Λ : MonoidAlgebra R G) :
    IsLeftIntegral R Λ ↔ ∃ c : R, Λ = c • groupSum R G := by
  constructor
  · intro h
    refine ⟨Λ.coeff 1, eq_smul_groupSum_of_coeff_eq Λ
      (coeff_eq_coeff_one_of_single_mul Λ fun g => ?_)⟩
    rw [h, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
  · rintro ⟨c, rfl⟩
    exact isLeftIntegral_groupSum.smul c

/-- The right integrals in the group algebra of a finite group are the multiples of the sum of
the group. -/
theorem isRightIntegral_groupAlgebra_iff [Fintype G] (Λ : MonoidAlgebra R G) :
    IsRightIntegral R Λ ↔ ∃ c : R, Λ = c • groupSum R G := by
  constructor
  · intro h
    refine ⟨Λ.coeff 1, eq_smul_groupSum_of_coeff_eq Λ
      (coeff_eq_coeff_one_of_mul_single Λ fun g => ?_)⟩
    rw [h, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
  · rintro ⟨c, rfl⟩
    exact isRightIntegral_groupSum.smul c

/-- The group algebra of an infinite group has no left integral but zero. -/
theorem isLeftIntegral_groupAlgebra_iff_of_infinite [Infinite G] (Λ : MonoidAlgebra R G) :
    IsLeftIntegral R Λ ↔ Λ = 0 := by
  constructor
  · intro h
    refine eq_zero_of_coeff_eq Λ (coeff_eq_coeff_one_of_single_mul Λ fun g => ?_)
    rw [h, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
  · rintro rfl
    exact isLeftIntegral_zero

/-- The group algebra of an infinite group has no right integral but zero. -/
theorem isRightIntegral_groupAlgebra_iff_of_infinite [Infinite G] (Λ : MonoidAlgebra R G) :
    IsRightIntegral R Λ ↔ Λ = 0 := by
  constructor
  · intro h
    refine eq_zero_of_coeff_eq Λ (coeff_eq_coeff_one_of_mul_single Λ fun g => ?_)
    rw [h, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
  · rintro rfl
    exact isRightIntegral_zero

/-- Every group algebra is unimodular. -/
theorem isUnimodular_groupAlgebra : IsUnimodular R (MonoidAlgebra R G) := by
  intro Λ
  constructor
  · intro h x
    have hc : ∀ g, Λ.coeff g = Λ.coeff 1 := coeff_eq_coeff_one_of_single_mul Λ fun g => by
      rw [h, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.counit_single, CommSemiring.counit_apply,
        one_smul]
      ext k
      rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, hc, hc k]
    | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
    | smul r x hx => rw [mul_smul_comm, hx, map_smul, smul_assoc]
  · intro h x
    have hc : ∀ g, Λ.coeff g = Λ.coeff 1 := coeff_eq_coeff_one_of_mul_single Λ fun g => by
      rw [h, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.counit_single, CommSemiring.counit_apply,
        one_smul]
      ext k
      rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, hc, hc k]
    | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
    | smul r x hx => rw [smul_mul_assoc, hx, map_smul, smul_assoc]

/-- Every group algebra is involutory. -/
theorem isInvolutory_groupAlgebra : IsInvolutory R (MonoidAlgebra R G) :=
  isInvolutory_of_cocomm

/-- `(id ⊗ φ) (Δ (r g)) = φ (r g) • g` in a group algebra. -/
theorem rid_lTensor_comul_single (φ : MonoidAlgebra R G →ₗ[R] R) (g : G) (r : R) :
    TensorProduct.rid R (MonoidAlgebra R G)
      (φ.lTensor (MonoidAlgebra R G) (comul (MonoidAlgebra.single g r))) =
      φ (MonoidAlgebra.single g r) • MonoidAlgebra.single g 1 := by
  simp [MonoidAlgebra.comul_single]

/-- `(φ ⊗ id) (Δ (r g)) = φ g • r g` in a group algebra. -/
theorem lid_rTensor_comul_single (φ : MonoidAlgebra R G →ₗ[R] R) (g : G) (r : R) :
    TensorProduct.lid R (MonoidAlgebra R G)
      (φ.rTensor (MonoidAlgebra R G) (comul (MonoidAlgebra.single g r))) =
      φ (MonoidAlgebra.single g 1) • MonoidAlgebra.single g r := by
  simp [MonoidAlgebra.comul_single]

/-- The left integrals on a group algebra are the linear forms that vanish on every group
element other than the unit. -/
theorem isLeftIntegralOn_groupAlgebra_iff (φ : MonoidAlgebra R G →ₗ[R] R) :
    IsLeftIntegralOn R φ ↔ ∀ g : G, g ≠ 1 → φ (MonoidAlgebra.single g 1) = 0 := by
  classical
  constructor
  · intro h g hg
    have h1 := h (MonoidAlgebra.single g 1)
    rw [rid_lTensor_comul_single] at h1
    have h2 := congrArg (fun f : MonoidAlgebra R G => f.coeff g) h1
    simpa [MonoidAlgebra.one_def, Finsupp.single_apply, hg, Ne.symm hg] using h2
  · intro h x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, rid_lTensor_comul_single]
      by_cases hg : g = 1
      · subst hg; rfl
      · rw [h g hg, zero_smul, zero_smul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, add_smul]
    | smul r x hx => rw [map_smul, map_smul, map_smul, hx, map_smul, smul_assoc]

/-- The right integrals on a group algebra are the linear forms that vanish on every group
element other than the unit. -/
theorem isRightIntegralOn_groupAlgebra_iff (φ : MonoidAlgebra R G →ₗ[R] R) :
    IsRightIntegralOn R φ ↔ ∀ g : G, g ≠ 1 → φ (MonoidAlgebra.single g 1) = 0 := by
  classical
  constructor
  · intro h g hg
    have h1 := h (MonoidAlgebra.single g 1)
    rw [lid_rTensor_comul_single] at h1
    have h2 := congrArg (fun f : MonoidAlgebra R G => f.coeff g) h1
    simpa [MonoidAlgebra.one_def, Finsupp.single_apply, hg, Ne.symm hg] using h2
  · intro h x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, lid_rTensor_comul_single]
      by_cases hg : g = 1
      · subst hg; rfl
      · rw [h g hg, zero_smul, zero_smul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, add_smul]
    | smul r x hx => rw [map_smul, map_smul, map_smul, hx, map_smul, smul_assoc]

/-- The coefficient of the unit is a left integral on every group algebra. -/
theorem isLeftIntegralOn_coeffOne : IsLeftIntegralOn R (coeffOne R G) := by
  classical
  rw [isLeftIntegralOn_groupAlgebra_iff]
  intro g hg
  rw [coeffOne_single, if_neg hg]

/-- The coefficient of the unit is a right integral on every group algebra. -/
theorem isRightIntegralOn_coeffOne : IsRightIntegralOn R (coeffOne R G) := by
  classical
  rw [isRightIntegralOn_groupAlgebra_iff]
  intro g hg
  rw [coeffOne_single, if_neg hg]

end GroupAlgebra

section AdInvariant

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

variable (k A) in
/-- Right multiplication by the antipode, `a ↦ (z ↦ z * S a)`, as an algebra homomorphism into
the endomorphisms of `A`. -/
noncomputable def mulRightAntipode : A →ₐ[k] Module.End k A :=
  AlgHom.ofLinearMap ((LinearMap.mul k A).flip ∘ₗ antipode k)
    (by ext z; simp)
    (fun a b => by ext z; simp [antipode_mul_antidistrib, mul_assoc])

@[simp]
theorem mulRightAntipode_apply (a z : A) : mulRightAntipode k A a z = z * antipode k a := by
  simp [mulRightAntipode]

/-- Multiplication is recovered from the adjoint action: `a * b = ∑ a₁ ▷ (b * S² a₂)`. -/
theorem mul_eq_sum_adjoint (a b : A) :
    a * b = ∑ i ∈ (ℛ k a).index,
      adjoint k ((ℛ k a).left i) (b * antipode k (antipode k ((ℛ k a).right i))) := by
  have h1 : toConv (adjoint k : A →ₗ[k] Module.End k A) =
      toConv (LinearMap.mul k A : A →ₗ[k] Module.End k A) *
        toConv (mulRightAntipode k A).toLinearMap := by
    ext c z
    rw [(ℛ k c).convMul_apply]
    simp [adjoint_eq_sum, mul_assoc]
  have h2 : toConv (LinearMap.mul k A : A →ₗ[k] Module.End k A) =
      toConv (adjoint k : A →ₗ[k] Module.End k A) *
        toConv ((mulRightAntipode k A).toLinearMap ∘ₗ antipode k) := by
    rw [h1, mul_assoc, toConv_mul_comp_antipode, mul_one]
  have h3 := congrArg (fun F : WithConv (A →ₗ[k] Module.End k A) => F a b) h2
  simp only [(ℛ k a).convMul_apply] at h3
  simpa using h3

/-- An ad-invariant linear form `f` satisfies `f (a * b) = f (b * S² a)`. -/
theorem IsAdInvariant.apply_mul_comm {f : A →ₗ[k] k} (hf : IsAdInvariant k f) (a b : A) :
    f (a * b) = f (b * antipode k (antipode k a)) := by
  have hf' : ∀ x y : A, f (adjoint k x y) = counit (R := k) x * f y := hf
  rw [mul_eq_sum_adjoint (k := k) a b, map_sum]
  simp_rw [hf']
  have h : ∀ i, counit (R := k) ((ℛ k a).left i) *
      f (b * antipode k (antipode k ((ℛ k a).right i))) =
      f (b * antipode k (antipode k (counit (R := k) ((ℛ k a).left i) • (ℛ k a).right i))) := by
    intro i
    simp
  simp_rw [h]
  rw [← map_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, sum_counit_smul (ℛ k a)]

/-- A central element commutes with the adjoint action. -/
theorem adjoint_central_mul {v : A} (hc : ∀ x : A, v * x = x * v) (x z : A) :
    adjoint k x (v * z) = v * adjoint k x z := by
  rw [adjoint_eq_sum, adjoint_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← hc, mul_assoc, mul_assoc, mul_assoc]

/-- Translating an ad-invariant linear form by a central element gives an ad-invariant form. -/
theorem IsAdInvariant.comp_mulLeft {f : A →ₗ[k] k} (hf : IsAdInvariant k f) {v : A}
    (hc : ∀ x : A, v * x = x * v) : IsAdInvariant k (f ∘ₗ LinearMap.mulLeft k v) := fun x z => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, ← adjoint_central_mul hc, hf x (v * z)]

end AdInvariant

end Hopf
