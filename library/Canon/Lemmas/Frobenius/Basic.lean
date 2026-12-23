import Canon.Frobenius.Basic
import Canon.Lemmas.Frobenius.DualBases
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Basic theory of Frobenius algebras

For a Frobenius algebra `A` over a commutative semiring `R` (`FrobeniusAlgebra R A`) we prove:

* the coproduct is `A`-linear on both sides and is determined by `Δ 1`
  (`comul_eq_mulLeft_comul_one`, `comul_eq_mulRight_comul_one`);
* the snake identities `∑ ε (a * x i) • y i = a = ∑ ε (y i * a) • x i` for `Δ 1 = ∑ x i ⊗ y i`;
* the form `(a, b) ↦ ε (a * b)` separates points on both sides, and `A` is a finitely generated
  projective module;
* a Frobenius coalgebra structure is determined by its counit (`coalgebra_eq_of_counit_eq`);
* homomorphisms of Frobenius algebras are bijective (`bialgHom_bijective`);
* a commutative Frobenius algebra is cocommutative (`isCocomm`);
* over a field, a finite-dimensional algebra with a linear form whose kernel contains no non-zero
  left ideal carries a Frobenius coalgebra structure with that counit
  (`exists_coalgebra_of_form`); conversely the kernel of the counit of a Frobenius algebra contains
  no non-zero left ideal (`ideal_eq_bot_of_counit_eq_zero`);
* a bialgebra that is Frobenius for its own coproduct and counit consists of scalars
  (`eq_counit_smul_one_of_bialgebra`);
* in a symmetric Frobenius algebra `Δ 1` is fixed by the flip (`comm_comul_one`), and commutative
  Frobenius algebras are symmetric (`isSymmetric_of_comm`);
* the Frobenius law on elements, `Δ (a * b) = (a ⊗ 1) * Δ b = Δ a * (1 ⊗ b)`
  (`comul_mul_eq_tmul_one_mul`, `comul_mul_eq_mul_one_tmul`, `of_comul_mul`);
* every homomorphism of Frobenius algebras has an inverse homomorphism
  (`exists_bialgHom_inverse`);
* the tensor product of two Frobenius algebras is a Frobenius algebra (`tensorProduct`), and it
  is symmetric if both factors are (`isSymmetric_tensorProduct`);
* the ground ring is a Frobenius algebra (`self`);
* an isomorphism of algebras between Frobenius algebras that preserves the counit is a
  homomorphism of Frobenius algebras (`comul_algEquiv`, `exists_bialgHom_of_algEquiv`).
-/

open scoped TensorProduct
open Coalgebra

namespace FrobeniusAlgebra

variable {R : Type*} {A : Type*} {B : Type*} {ι : Type*} [CommSemiring R] [Semiring A]
  [Algebra R A] [Semiring B] [Algebra R B]

section Aux

/-- Multiplying the left leg after reassociating: `(μ ⊗ 1) (a ⊗ (x ⊗ y)) = (a * x) ⊗ y`. -/
theorem mul_rTensor_assoc_symm_tmul (a : A) (t : A ⊗[R] A) :
    (LinearMap.mul' R A).rTensor A ((TensorProduct.assoc R A A A).symm (a ⊗ₜ[R] t)) =
      (LinearMap.mulLeft R a).rTensor A t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- Multiplying the right leg after reassociating: `(1 ⊗ μ) ((x ⊗ y) ⊗ b) = x ⊗ (y * b)`. -/
theorem mul_lTensor_assoc_tmul (t : A ⊗[R] A) (b : A) :
    (LinearMap.mul' R A).lTensor A (TensorProduct.assoc R A A A (t ⊗ₜ[R] b)) =
      (LinearMap.mulRight R b).lTensor A t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- The coalgebra built from a linear form and a copairing is a Frobenius algebra. -/
theorem of_copairing (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a) :
    @FrobeniusAlgebra R A _ _ _ (Frobenius.coalgebraOfCopairing ε s x y h₁ h₂) :=
  @FrobeniusAlgebra.mk R A _ _ _ (Frobenius.coalgebraOfCopairing ε s x y h₁ h₂)
    (Frobenius.copairingComul_comp_mul_eq_rTensor s x y)
    (Frobenius.copairingComul_comp_mul_eq_lTensor ε s x y h₁ h₂)

end Aux

section Frobenius

variable [Coalgebra R A] [FrobeniusAlgebra R A]

/-- The coproduct is left `A`-linear: `Δ (a * b) = (a ⊗ 1) · Δ b`. -/
theorem comul_mul_eq_mulLeft (a b : A) :
    (comul (a * b) : A ⊗[R] A) = (LinearMap.mulLeft R a).rTensor A (comul b) := by
  have h := LinearMap.congr_fun (comul_comp_mul_eq_rTensor (R := R) (A := A)) (a ⊗ₜ[R] b)
  simpa [mul_rTensor_assoc_symm_tmul] using h

/-- The coproduct is right `A`-linear: `Δ (a * b) = Δ a · (1 ⊗ b)`. -/
theorem comul_mul_eq_mulRight (a b : A) :
    (comul (a * b) : A ⊗[R] A) = (LinearMap.mulRight R b).lTensor A (comul a) := by
  have h := LinearMap.congr_fun (comul_comp_mul_eq_lTensor (R := R) (A := A)) (a ⊗ₜ[R] b)
  simpa [mul_lTensor_assoc_tmul] using h

/-- The coproduct is determined by its value at `1`: `Δ a = (a ⊗ 1) · Δ 1`. -/
theorem comul_eq_mulLeft_comul_one (a : A) :
    (comul a : A ⊗[R] A) = (LinearMap.mulLeft R a).rTensor A (comul 1) := by
  simpa using comul_mul_eq_mulLeft (R := R) a 1

/-- The coproduct is determined by its value at `1`: `Δ a = Δ 1 · (1 ⊗ a)`. -/
theorem comul_eq_mulRight_comul_one (a : A) :
    (comul a : A ⊗[R] A) = (LinearMap.mulRight R a).lTensor A (comul 1) := by
  simpa using comul_mul_eq_mulRight (R := R) 1 a

/-- The element `Δ 1` is central: `(a ⊗ 1) · Δ 1 = Δ 1 · (1 ⊗ a)`. -/
theorem mulLeft_comul_one_eq_mulRight (a : A) :
    (LinearMap.mulLeft R a).rTensor A (comul 1 : A ⊗[R] A) =
      (LinearMap.mulRight R a).lTensor A (comul 1) := by
  rw [← comul_eq_mulLeft_comul_one, ← comul_eq_mulRight_comul_one]

/-- For any expression `Δ 1 = ∑ x i ⊗ y i`, the coproduct is `Δ a = ∑ (a * x i) ⊗ y i`. -/
theorem comul_eq_sum_mul_tmul (s : Finset ι) (x y : ι → A)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] y i = comul (1 : A)) (a : A) :
    (comul a : A ⊗[R] A) = ∑ i ∈ s, (a * x i) ⊗ₜ[R] y i := by
  rw [comul_eq_mulLeft_comul_one, ← h, map_sum]
  simp

/-- For any expression `Δ 1 = ∑ x i ⊗ y i`, the coproduct is `Δ a = ∑ x i ⊗ (y i * a)`. -/
theorem comul_eq_sum_tmul_mul (s : Finset ι) (x y : ι → A)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] y i = comul (1 : A)) (a : A) :
    (comul a : A ⊗[R] A) = ∑ i ∈ s, x i ⊗ₜ[R] (y i * a) := by
  rw [comul_eq_mulRight_comul_one, ← h, map_sum]
  simp

/-- First snake identity: if `Δ 1 = ∑ x i ⊗ y i` then `∑ ε (a * x i) • y i = a`. -/
theorem sum_counit_mul_smul (s : Finset ι) (x y : ι → A)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] y i = comul (1 : A)) (a : A) :
    ∑ i ∈ s, (counit (a * x i) : R) • y i = a := by
  have h' := rTensor_counit_comul (R := R) a
  rw [comul_eq_sum_mul_tmul s x y h, map_sum] at h'
  simpa using congrArg (TensorProduct.lid R A) h'

/-- Second snake identity: if `Δ 1 = ∑ x i ⊗ y i` then `∑ ε (y i * a) • x i = a`. -/
theorem sum_counit_mul_smul' (s : Finset ι) (x y : ι → A)
    (h : ∑ i ∈ s, x i ⊗ₜ[R] y i = comul (1 : A)) (a : A) :
    ∑ i ∈ s, (counit (y i * a) : R) • x i = a := by
  have h' := lTensor_counit_comul (R := R) a
  rw [comul_eq_sum_tmul_mul s x y h, map_sum] at h'
  simpa using congrArg (TensorProduct.rid R A) h'

omit [FrobeniusAlgebra R A] in
variable (R A) in
/-- The element `Δ 1` of a coalgebra is a finite sum of pure tensors `x ⊗ y`, indexed by a finite
set of pairs `(x, y)`. -/
theorem exists_comul_one_eq_sum :
    ∃ S : Finset (A × A), ∑ i ∈ S, i.1 ⊗ₜ[R] i.2 = comul (1 : A) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := R) (comul (1 : A))
  exact ⟨S, hS.symm⟩

/-- The form `(a, b) ↦ ε (a * b)` separates points on the left. -/
theorem eq_of_counit_mul_left {a a' : A} (h : ∀ b : A, (counit (a * b) : R) = counit (a' * b)) :
    a = a' := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  rw [← sum_counit_mul_smul S Prod.fst Prod.snd hS a,
    ← sum_counit_mul_smul S Prod.fst Prod.snd hS a']
  simp [h]

/-- The form `(a, b) ↦ ε (a * b)` separates points on the right. -/
theorem eq_of_counit_mul_right {a a' : A} (h : ∀ b : A, (counit (b * a) : R) = counit (b * a')) :
    a = a' := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  rw [← sum_counit_mul_smul' S Prod.fst Prod.snd hS a,
    ← sum_counit_mul_smul' S Prod.fst Prod.snd hS a']
  simp [h]

variable (R A) in
/-- A Frobenius algebra is finitely generated as a module. -/
theorem moduleFinite : Module.Finite R A := by
  classical
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  refine ⟨⟨S.image Prod.snd, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  rw [← sum_counit_mul_smul S Prod.fst Prod.snd hS a]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))

variable (R A) in
/-- A Frobenius algebra is projective as a module. -/
theorem moduleProjective : Module.Projective R A := by
  classical
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  let i : A →ₗ[R] (S → R) :=
    LinearMap.pi fun j => (counit : A →ₗ[R] R) ∘ₗ LinearMap.mulRight R (j : A × A).1
  let p : (S → R) →ₗ[R] A := Fintype.linearCombination R fun j => (j : A × A).2
  refine Module.Projective.of_split i p ?_
  ext a
  have h := sum_counit_mul_smul S Prod.fst Prod.snd hS a
  rw [← Finset.sum_coe_sort] at h
  simpa [i, p, Fintype.linearCombination_apply] using h

/-- In a Frobenius algebra the coproduct is `a ↦ ∑ (a * x i) ⊗ y i` for every finite family
of pairs with `∑ ε (a * x i) • y i = a`. -/
theorem comul_eq_copairingComul (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, (counit (a * x i) : R) • y i = a) :
    (comul : A →ₗ[R] A ⊗[R] A) = Frobenius.copairingComul R s x y := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  have key : ∑ i ∈ S, i.1 ⊗ₜ[R] i.2 = ∑ j ∈ s, x j ⊗ₜ[R] y j :=
    Frobenius.copairing_unique (counit : A →ₗ[R] R) S Prod.fst Prod.snd s x y
      (sum_counit_mul_smul' S Prod.fst Prod.snd hS) h₁
  ext a
  rw [comul_eq_mulLeft_comul_one, ← hS, key, Frobenius.copairingComul_apply, map_sum]
  simp

/-- In a Frobenius algebra `Δ a = ∑ (a * x i) ⊗ y i` for every finite family of pairs with
`∑ ε (a * x i) • y i = a`. -/
theorem comul_apply_of_copairing (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, (counit (a * x i) : R) • y i = a) (a : A) :
    (comul a : A ⊗[R] A) = ∑ i ∈ s, (a * x i) ⊗ₜ[R] y i := by
  rw [comul_eq_copairingComul s x y h₁, Frobenius.copairingComul_apply]

end Frobenius

/-- Two Frobenius coalgebra structures on an algebra with the same counit have the same
coproduct. -/
theorem comul_eq_of_counit_eq (c₁ c₂ : Coalgebra R A) (h₁ : @FrobeniusAlgebra R A _ _ _ c₁)
    (h₂ : @FrobeniusAlgebra R A _ _ _ c₂)
    (h : @Coalgebra.counit R A _ _ _ c₁.toCoalgebraStruct =
      @Coalgebra.counit R A _ _ _ c₂.toCoalgebraStruct) :
    @Coalgebra.comul R A _ _ _ c₁.toCoalgebraStruct =
      @Coalgebra.comul R A _ _ _ c₂.toCoalgebraStruct := by
  obtain ⟨S, hS⟩ := @exists_comul_one_eq_sum R A _ _ _ c₂
  have f₂ := @sum_counit_mul_smul R A (A × A) _ _ _ c₂ h₂ S Prod.fst Prod.snd hS
  have e₂ := @comul_eq_copairingComul R A (A × A) _ _ _ c₂ h₂ S Prod.fst Prod.snd f₂
  rw [← h] at f₂
  have e₁ := @comul_eq_copairingComul R A (A × A) _ _ _ c₁ h₁ S Prod.fst Prod.snd f₂
  rw [e₁, e₂]

/-- A Frobenius coalgebra structure on an algebra is determined by its counit. -/
theorem coalgebra_eq_of_counit_eq (c₁ c₂ : Coalgebra R A) (h₁ : @FrobeniusAlgebra R A _ _ _ c₁)
    (h₂ : @FrobeniusAlgebra R A _ _ _ c₂)
    (h : @Coalgebra.counit R A _ _ _ c₁.toCoalgebraStruct =
      @Coalgebra.counit R A _ _ _ c₂.toCoalgebraStruct) : c₁ = c₂ :=
  Frobenius.coalgebra_ext c₁ c₂ (comul_eq_of_counit_eq c₁ c₂ h₁ h₂ h) h

section Hom

variable [Coalgebra R A] [Coalgebra R B]

/-- A homomorphism out of a Frobenius algebra is injective. -/
theorem bialgHom_injective [FrobeniusAlgebra R A] (f : A →ₐc[R] B) : Function.Injective f := by
  intro a a' h
  refine eq_of_counit_mul_left (R := R) fun b => ?_
  have e₁ : (counit (f (a * b)) : R) = counit (a * b) := CoalgHomClass.counit_comp_apply f (a * b)
  have e₂ : (counit (f (a' * b)) : R) = counit (a' * b) :=
    CoalgHomClass.counit_comp_apply f (a' * b)
  rw [← e₁, ← e₂, map_mul f, map_mul f, h]

/-- A homomorphism into a Frobenius algebra is surjective. -/
theorem bialgHom_surjective [FrobeniusAlgebra R B] (f : A →ₐc[R] B) : Function.Surjective f := by
  intro b
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := R) (comul (1 : A))
  have hr : ∑ i ∈ S, f i.1 ⊗ₜ[R] f i.2 = comul (1 : B) := by
    have h := CoalgHomClass.map_comp_comul_apply f (1 : A)
    rw [hS, map_sum, map_one] at h
    simpa using h
  refine ⟨∑ i ∈ S, (counit (b * f i.1) : R) • i.2, ?_⟩
  rw [map_sum]
  simpa using sum_counit_mul_smul S (fun i => f i.1) (fun i => f i.2) hr b

/-- A homomorphism of Frobenius algebras is bijective. -/
theorem bialgHom_bijective [FrobeniusAlgebra R A] [FrobeniusAlgebra R B] (f : A →ₐc[R] B) :
    Function.Bijective f :=
  ⟨bialgHom_injective f, bialgHom_surjective f⟩

end Hom

section Comm

variable {R : Type*} {A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- A commutative Frobenius algebra is cocommutative. -/
theorem isCocomm : Coalgebra.IsCocomm R A := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  have h₁ : ∀ a, ∑ i ∈ S, (counit (a * i.2) : R) • i.1 = a := fun a => by
    simpa [mul_comm] using sum_counit_mul_smul' S Prod.fst Prod.snd hS a
  refine ⟨?_⟩
  ext a
  rw [LinearMap.comp_apply]
  conv_lhs => rw [comul_apply_of_copairing S Prod.snd Prod.fst h₁ a]
  rw [comul_eq_sum_tmul_mul S Prod.fst Prod.snd hS a, LinearEquiv.coe_coe, map_sum]
  simp [mul_comm]

end Comm

section Field

variable {K : Type*} {A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- Over a field, a finite-dimensional algebra with a linear form whose kernel contains no
non-zero left ideal carries a Frobenius coalgebra structure with that form as counit. -/
theorem exists_coalgebra_of_form (ε : A →ₗ[K] K)
    (hε : ∀ a : A, (∀ b : A, ε (b * a) = 0) → a = 0) :
    ∃ c : Coalgebra K A, @Coalgebra.counit K A _ _ _ c.toCoalgebraStruct = ε ∧
      @FrobeniusAlgebra K A _ _ _ c := by
  classical
  let F : LinearMap.BilinForm K A := (LinearMap.mul K A).compr₂ ε
  have hF : ∀ a b, F a b = ε (a * b) := fun a b => rfl
  have hnd : F.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingRight hε
  let b := Module.finBasis K A
  let d := F.dualBasis hnd b
  have h₁ : ∀ a, ∑ i ∈ Finset.univ, ε (a * b i) • d i = a := fun a => by
    conv_rhs => rw [← d.sum_repr a]
    simp [d, hF]
  have h₂ : ∀ a, ∑ i ∈ Finset.univ, ε (d i * a) • b i = a := fun a => by
    conv_rhs => rw [← b.sum_repr a]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    conv_lhs => rw [← b.sum_repr a]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, ← hF, d,
      LinearMap.BilinForm.apply_dualBasis_left]
    simp
  exact ⟨Frobenius.coalgebraOfCopairing ε Finset.univ b d h₁ h₂, rfl, of_copairing ε _ b d h₁ h₂⟩

end Field

section Bialgebra

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [FrobeniusAlgebra R A]

/-- A bialgebra whose own coproduct and counit satisfy the Frobenius law consists of scalar
multiples of `1`. -/
theorem eq_counit_smul_one_of_bialgebra (a : A) : a = (counit a : R) • (1 : A) := by
  have h := comul_eq_mulLeft_comul_one (R := R) a
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def] at h
  have h' := congrArg (TensorProduct.lid R A ∘ (counit : A →ₗ[R] R).rTensor A) h
  simpa using h'

end Bialgebra

section Ring

variable {R : Type*} {A : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

/-- The kernel of the counit of a Frobenius algebra contains no non-zero left ideal. -/
theorem ideal_eq_bot_of_counit_eq_zero (I : Ideal A) (h : ∀ a ∈ I, (counit a : R) = 0) :
    I = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  refine eq_of_counit_mul_right (R := R) fun b => ?_
  rw [mul_zero, map_zero]
  exact h _ (I.mul_mem_left b ha)

end Ring

section Symmetric

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A]

/-- In a symmetric Frobenius algebra the element `Δ 1` is invariant under the flip of
`A ⊗ A`. -/
theorem comm_comul_one [IsSymmetric R A] :
    TensorProduct.comm R A A (comul (1 : A)) = comul (1 : A) := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  have h₁ : ∀ a, ∑ i ∈ S, (counit (a * i.2) : R) • i.1 = a := fun a => by
    simpa [IsSymmetric.counit_mul_comm (R := R) a] using
      sum_counit_mul_smul' S Prod.fst Prod.snd hS a
  have e := comul_apply_of_copairing S Prod.snd Prod.fst h₁ (1 : A)
  conv_lhs => rw [← hS]
  rw [e, map_sum]
  simp

end Symmetric

/-- A commutative Frobenius algebra is symmetric. -/
theorem isSymmetric_of_comm {R : Type*} {A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [Coalgebra R A] [FrobeniusAlgebra R A] : IsSymmetric R A where
  counit_mul_comm a b := by rw [mul_comm]

section Inverse

variable {R : Type*} {A : Type*} {B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Coalgebra R A] [Coalgebra R B]

/-- A bijective map of algebras and coalgebras has an inverse that is again a map of algebras
and coalgebras. -/
theorem exists_bialgHom_inverse_of_bijective (f : A →ₐc[R] B) (hf : Function.Bijective f) :
    ∃ g : B →ₐc[R] A, g.comp f = BialgHom.id R A ∧ f.comp g = BialgHom.id R B := by
  let e : A ≃ₗ[R] B := LinearEquiv.ofBijective (f : A →ₗ[R] B) hf
  have he : ∀ a, e a = f a := fun a => rfl
  have hes : ∀ b, f (e.symm b) = b := fun b => e.apply_symm_apply b
  have hse : ∀ a, e.symm (f a) = a := fun a => e.symm_apply_apply a
  let g : B →ₐc[R] A :=
    { e.symm.toLinearMap with
      counit_comp := by
        ext b
        have h := CoalgHomClass.counit_comp_apply f (e.symm b)
        rw [hes] at h
        exact h.symm
      map_comp_comul := by
        ext b
        have h := CoalgHomClass.map_comp_comul_apply f (e.symm b)
        rw [hes] at h
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
        rw [← h, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
        have hid : e.symm.toLinearMap ∘ₗ (f : A →ₗ[R] B) = LinearMap.id := by
          ext a
          exact hse a
        rw [hid, TensorProduct.map_id, LinearMap.id_apply]
      map_one' := by
        change e.symm 1 = 1
        rw [← map_one f, hse]
      map_mul' := fun x y => by
        change e.symm (x * y) = e.symm x * e.symm y
        apply hf.1
        rw [hes, map_mul, hes, hes] }
  refine ⟨g, ?_, ?_⟩
  · apply DFunLike.ext
    intro a
    exact hse a
  · apply DFunLike.ext
    intro b
    exact hes b

/-- Every homomorphism of Frobenius algebras has an inverse homomorphism. -/
theorem exists_bialgHom_inverse [FrobeniusAlgebra R A] [FrobeniusAlgebra R B] (f : A →ₐc[R] B) :
    ∃ g : B →ₐc[R] A, g.comp f = BialgHom.id R A ∧ f.comp g = BialgHom.id R B :=
  exists_bialgHom_inverse_of_bijective f (bialgHom_bijective f)

end Inverse

section Elementwise

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Left multiplication on the first factor is multiplication by `a ⊗ 1` in `A ⊗ A`. -/
theorem mulLeft_rTensor_apply (a : A) (t : A ⊗[R] A) :
    (LinearMap.mulLeft R a).rTensor A t = (a ⊗ₜ[R] (1 : A)) * t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- Right multiplication on the second factor is multiplication by `1 ⊗ a` in `A ⊗ A`. -/
theorem mulRight_lTensor_apply (a : A) (t : A ⊗[R] A) :
    (LinearMap.mulRight R a).lTensor A t = t * ((1 : A) ⊗ₜ[R] a) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

variable [Coalgebra R A]

/-- In a Frobenius algebra `Δ (a * b) = (a ⊗ 1) * Δ b`, the product being that of `A ⊗ A`. -/
theorem comul_mul_eq_tmul_one_mul [FrobeniusAlgebra R A] (a b : A) :
    (comul (a * b) : A ⊗[R] A) = (a ⊗ₜ[R] (1 : A)) * comul b := by
  rw [comul_mul_eq_mulLeft, mulLeft_rTensor_apply]

/-- In a Frobenius algebra `Δ (a * b) = Δ a * (1 ⊗ b)`, the product being that of `A ⊗ A`. -/
theorem comul_mul_eq_mul_one_tmul [FrobeniusAlgebra R A] (a b : A) :
    (comul (a * b) : A ⊗[R] A) = comul a * ((1 : A) ⊗ₜ[R] b) := by
  rw [comul_mul_eq_mulRight, mulRight_lTensor_apply]

/-- An algebra with a coalgebra structure such that `Δ (a * b) = (a ⊗ 1) * Δ b = Δ a * (1 ⊗ b)`
for all `a`, `b` is a Frobenius algebra. -/
theorem of_comul_mul (h₁ : ∀ a b : A, (comul (a * b) : A ⊗[R] A) = (a ⊗ₜ[R] (1 : A)) * comul b)
    (h₂ : ∀ a b : A, (comul (a * b) : A ⊗[R] A) = comul a * ((1 : A) ⊗ₜ[R] b)) :
    FrobeniusAlgebra R A where
  comul_comp_mul_eq_rTensor := by
    ext a b
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
      TensorProduct.curry_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
      LinearEquiv.coe_coe, LinearMap.lTensor_tmul]
    rw [mul_rTensor_assoc_symm_tmul, mulLeft_rTensor_apply, h₁]
  comul_comp_mul_eq_lTensor := by
    ext a b
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
      TensorProduct.curry_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
      LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
    rw [mul_lTensor_assoc_tmul, mulRight_lTensor_apply, h₂]

end Elementwise

section TensorProduct

variable {R : Type*} {A : Type*} {B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B]

/-- The middle-four interchange turns `(a ⊗ 1) * t ⊗ (b ⊗ 1) * s` into
`((a ⊗ b) ⊗ 1) * (t ⊗ s)`. -/
theorem tensorTensorTensorComm_tmul_one_mul (a : A) (b : B) (t : A ⊗[R] A) (s : B ⊗[R] B) :
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R A A B B
        (((a ⊗ₜ[R] (1 : A)) * t) ⊗ₜ[R] ((b ⊗ₜ[R] (1 : B)) * s)) =
      ((a ⊗ₜ[R] b) ⊗ₜ[R] (1 : A ⊗[R] B)) *
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R A A B B (t ⊗ₜ[R] s) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp [Algebra.TensorProduct.one_def]
    | add s₁ s₂ h₁ h₂ => simp only [mul_add, TensorProduct.tmul_add, map_add, h₁, h₂]
  | add t₁ t₂ h₁ h₂ => simp only [mul_add, TensorProduct.add_tmul, map_add, h₁, h₂]

/-- The middle-four interchange turns `t * (1 ⊗ a) ⊗ s * (1 ⊗ b)` into
`(t ⊗ s) * (1 ⊗ (a ⊗ b))`. -/
theorem tensorTensorTensorComm_mul_one_tmul (a : A) (b : B) (t : A ⊗[R] A) (s : B ⊗[R] B) :
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R A A B B
        ((t * ((1 : A) ⊗ₜ[R] a)) ⊗ₜ[R] (s * ((1 : B) ⊗ₜ[R] b))) =
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R A A B B (t ⊗ₜ[R] s) *
        ((1 : A ⊗[R] B) ⊗ₜ[R] (a ⊗ₜ[R] b)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp [Algebra.TensorProduct.one_def]
    | add s₁ s₂ h₁ h₂ => simp only [add_mul, TensorProduct.tmul_add, map_add, h₁, h₂]
  | add t₁ t₂ h₁ h₂ => simp only [add_mul, TensorProduct.add_tmul, map_add, h₁, h₂]

variable [Coalgebra R A] [Coalgebra R B] [FrobeniusAlgebra R A] [FrobeniusAlgebra R B]

/-- The tensor product of two Frobenius algebras, with the tensor product algebra and coalgebra
structures, is a Frobenius algebra. -/
theorem tensorProduct : FrobeniusAlgebra R (A ⊗[R] B) := by
  refine of_comul_mul (fun u v => ?_) (fun u v => ?_)
  · induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul a' b' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comul_tmul,
          TensorProduct.comul_tmul, comul_mul_eq_tmul_one_mul, comul_mul_eq_tmul_one_mul,
          tensorTensorTensorComm_tmul_one_mul]
      | add v₁ v₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, TensorProduct.add_tmul, add_mul]
  · induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a' b' =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comul_tmul,
          TensorProduct.comul_tmul, comul_mul_eq_mul_one_tmul, comul_mul_eq_mul_one_tmul,
          tensorTensorTensorComm_mul_one_tmul]
      | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
    | add v₁ v₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, TensorProduct.tmul_add, mul_add]

end TensorProduct

section TensorProductSymmetric

variable {R : Type*} {A : Type*} {B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Coalgebra R A] [Coalgebra R B]

/-- The counit of a tensor product of two coalgebras on algebras is a trace as soon as both
counits are. -/
theorem counit_tensorProduct_mul_comm
    (hA : ∀ a a' : A, (counit (a * a') : R) = counit (a' * a))
    (hB : ∀ b b' : B, (counit (b * b') : R) = counit (b' * b)) (u v : A ⊗[R] B) :
    (counit (u * v) : R) = counit (v * u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.counit_tmul, TensorProduct.counit_tmul, hA, hB]
    | add v₁ v₂ h₁ h₂ => rw [mul_add, add_mul, map_add, map_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ => rw [mul_add, add_mul, map_add, map_add, h₁, h₂]

/-- The tensor product of two symmetric Frobenius algebras is a symmetric Frobenius algebra. -/
theorem isSymmetric_tensorProduct [IsSymmetric R A] [IsSymmetric R B] :
    IsSymmetric R (A ⊗[R] B) :=
  { tensorProduct with
    counit_mul_comm := counit_tensorProduct_mul_comm IsSymmetric.counit_mul_comm
      IsSymmetric.counit_mul_comm }

end TensorProductSymmetric

section Self

/-- The ground ring, with its standard coalgebra structure (`Δ r = r • (1 ⊗ 1)`, `ε = id`), is a
Frobenius algebra. -/
theorem self (R : Type*) [CommSemiring R] : FrobeniusAlgebra R R := by
  have key : ∀ a b : R, (1 : R) ⊗ₜ[R] (a * b) = a ⊗ₜ[R] b := fun a b => by
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  constructor
  · apply TensorProduct.ext'
    intro a b
    simp [CommSemiring.comul_apply, key]
  · apply TensorProduct.ext'
    intro a b
    simp [CommSemiring.comul_apply, key]

end Self

section AlgEquiv

variable {R : Type*} {A : Type*} {B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Coalgebra R A] [Coalgebra R B] [FrobeniusAlgebra R A]
  [FrobeniusAlgebra R B]

/-- An isomorphism of algebras between two Frobenius algebras that preserves the counit preserves
the coproduct. -/
theorem comul_algEquiv (e : A ≃ₐ[R] B) (h : ∀ a : A, (counit (e a) : R) = counit a) (a : A) :
    (comul (e a) : B ⊗[R] B) = TensorProduct.map e.toLinearMap e.toLinearMap (comul a) := by
  obtain ⟨S, hS⟩ := exists_comul_one_eq_sum R A
  have hA := sum_counit_mul_smul S Prod.fst Prod.snd hS
  have hB : ∀ b : B, ∑ i ∈ S, (counit (b * e i.1) : R) • e i.2 = b := fun b => by
    have hb := congrArg e (hA (e.symm b))
    rw [map_sum, e.apply_symm_apply] at hb
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hb
    rw [map_smul, ← h (e.symm b * i.1), map_mul e (e.symm b) i.1, e.apply_symm_apply]
  rw [comul_apply_of_copairing S (fun i => e i.1) (fun i => e i.2) hB,
    comul_apply_of_copairing S Prod.fst Prod.snd hA, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, map_mul]

/-- An isomorphism of algebras between two Frobenius algebras that preserves the counit is a
homomorphism of Frobenius algebras. -/
theorem exists_bialgHom_of_algEquiv (e : A ≃ₐ[R] B)
    (h : ∀ a : A, (counit (e a) : R) = counit a) : ∃ f : A →ₐc[R] B, ∀ a : A, f a = e a :=
  ⟨{ toFun := e
     map_add' := map_add e
     map_smul' := map_smul e
     counit_comp := LinearMap.ext h
     map_comp_comul := LinearMap.ext fun a => (comul_algEquiv e h a).symm
     map_one' := map_one e
     map_mul' := map_mul e }, fun _ => rfl⟩

end AlgEquiv

end FrobeniusAlgebra
