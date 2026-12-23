/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Koszul
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.Derivation.Lie

/-!
# The Koszul complex is exact

Let `x` be a basis of a subspace of a vector space.  Contraction with the dual linear forms and
multiplication by the variables is a homotopy for the Koszul differential: together they give the
degree of a polynomial plus the number of factors from the subspace.  In characteristic zero this is
invertible in positive degree, and so the Koszul complex is exact there.

## Main results

* `exact_koszul`: exactness.
-/

noncomputable section

open Module TensorProduct MvPolynomial

namespace FurtherTheory.GinzburgKazhdan.Generation

/-- A positive number plus a sum of commuting idempotents is invertible. -/
theorem isUnit_natCast_add_sum {K A ι : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (s : Finset ι) {p : ι → A} (hp : ∀ i ∈ s, p i * p i = p i)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (p i) (p j)) {n : ℕ} (hn : n ≠ 0) :
    IsUnit ((n : A) + ∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.sum_empty, add_zero, ← map_natCast (algebraMap K A)]
    exact (IsUnit.mk0 (n : K) (Nat.cast_ne_zero.2 hn)).map _
  | insert i s hi ih =>
    have hs {m : ℕ} (hm : m ≠ 0) := ih (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
      (fun j hj l hl ↦ hc j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl)) hm
    obtain ⟨u, hu⟩ := hs hn
    obtain ⟨u', hu'⟩ := hs n.succ_ne_zero
    have he := hp i (Finset.mem_insert_self i s)
    have hes : Commute (p i) (∑ j ∈ s, p j) := Commute.sum_right _ _ _ fun j hj ↦
      hc i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
    have h : Commute (p i) u := hu ▸ (Nat.commute_cast _ n).add_right hes
    have h' : Commute (p i) u' := hu' ▸ (Nat.commute_cast _ (n + 1)).add_right hes
    have ha : (n : A) + ∑ j ∈ insert i s, p j = (1 - p i) * u + p i * u' := by
      rw [hu, hu', Finset.sum_insert hi]
      push_cast
      rw [sub_mul, one_mul, add_right_comm (n : A) 1, mul_add (p i) _ 1, mul_one]
      abel
    have hi1 : (1 - p i) * p i = 0 := by rw [sub_mul, one_mul, he, sub_self]
    have hi2 : p i * (1 - p i) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have hi3 : (1 - p i) * (1 - p i) = 1 - p i := by rw [mul_sub, mul_one, hi1, sub_zero]
    rw [ha]
    have c : Commute (1 - p i) u := (Commute.one_left _).sub_left h
    have c' : Commute (1 - p i) u' := (Commute.one_left _).sub_left h'
    refine ⟨⟨_, (1 - p i) * ↑u⁻¹ + p i * ↑u'⁻¹, ?_, ?_⟩, rfl⟩
    · rw [add_mul, mul_add, mul_add, c.symm.mul_mul_mul_comm, h.symm.mul_mul_mul_comm,
        c'.symm.mul_mul_mul_comm, h'.symm.mul_mul_mul_comm, hi1, hi2, hi3, he, Units.mul_inv,
        Units.mul_inv, zero_mul, zero_mul, add_zero, zero_add, mul_one, mul_one, sub_add_cancel]
    · rw [add_mul, mul_add, mul_add, c.units_inv_right.symm.mul_mul_mul_comm,
        h.units_inv_right.symm.mul_mul_mul_comm, c'.units_inv_right.symm.mul_mul_mul_comm,
        h'.units_inv_right.symm.mul_mul_mul_comm, hi1, hi2, hi3, he, Units.inv_mul,
        Units.inv_mul, zero_mul, zero_mul, add_zero, zero_add, mul_one, mul_one, sub_add_cancel]

variable {K L J : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Multiplication of a homogeneous polynomial by a variable. -/
def mulPoly (n : ℕ) (j : J) : Poly K J n →ₗ[K] Poly K J (n + 1) :=
  (LinearMap.mulLeft K (X j)).restrict fun p hp ↦ by
    rw [add_comm]
    exact (isHomogeneous_X K j).mul hp

/-- The product as a polynomial. -/
theorem coe_mulPoly (n : ℕ) (j : J) (p : Poly K J n) :
    (mulPoly n j p : MvPolynomial J K) = X j * (p : MvPolynomial J K) := rfl

/-- The derivative as a polynomial. -/
theorem coe_derivPoly (n : ℕ) (j : J) (p : Poly K J (n + 1)) :
    (derivPoly n j p : MvPolynomial J K) = pderiv j (p : MvPolynomial J K) := rfl

/-- The derivative of a product with a variable. -/
theorem derivPoly_mulPoly [DecidableEq J] (n : ℕ) (i j : J) (p : Poly K J (n + 1)) :
    derivPoly (n + 1) i (mulPoly (n + 1) j p) =
      (if i = j then p else 0) + mulPoly n j (derivPoly n i p) := by
  refine Subtype.ext ?_
  rw [coe_derivPoly, coe_mulPoly, Submodule.coe_add, coe_mulPoly, coe_derivPoly, pderiv_mul,
    pderiv_X]
  rcases eq_or_ne i j with rfl | h
  · rw [Pi.single_eq_same, one_mul, if_pos rfl]
  · rw [Pi.single_eq_of_ne h.symm, zero_mul, if_neg h, Submodule.coe_zero]

variable [Fintype J]

/-- Euler's identity. -/
theorem sum_mulPoly_derivPoly (n : ℕ) (p : Poly K J (n + 1)) :
    ∑ j, mulPoly n j (derivPoly n j p) = ((n + 1 : ℕ) : K) • p := by
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum, Nat.cast_smul_eq_nsmul]
  exact IsHomogeneous.sum_X_mul_pderiv p.2

/-- The factor of a wedge product along one vector of the subspace. -/
def wedgeContract (x : J → L) (ξ : J → Dual K L) (j : J) : End K (ExteriorAlgebra K L) :=
  LinearMap.mulLeft K (ExteriorAlgebra.ι K (x j)) ∘ₗ CliffordAlgebra.contractLeft (ξ j)

/-- The homotopy of the Koszul complex. -/
def koszulHomotopy (ξ : J → Dual K L) (n : ℕ) :
    Poly K J n ⊗[K] ExteriorAlgebra K L →ₗ[K] Poly K J (n + 1) ⊗[K] ExteriorAlgebra K L :=
  ∑ j, TensorProduct.map (mulPoly n j) (CliffordAlgebra.contractLeft (ξ j))

section Dual

variable [DecidableEq J] {x : J → L} {ξ : J → Dual K L}
  (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)

include hξ

/-- The homotopy formula. -/
theorem koszul_koszulHomotopy_add (n : ℕ) (z : Poly K J (n + 1) ⊗[K] ExteriorAlgebra K L) :
    koszul x (n + 1) (koszulHomotopy ξ (n + 1) z) + koszulHomotopy ξ n (koszul x n z) =
      (((n + 1 : ℕ) : End K (ExteriorAlgebra K L)) + ∑ j, wedgeContract x ξ j).lTensor _ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | add z z' hz hz' =>
    rw [map_add, map_add, map_add, map_add, map_add, ← hz, ← hz', add_add_add_comm]
  | tmul p w =>
    have h1 : koszul x (n + 1) (koszulHomotopy ξ (n + 1) (p ⊗ₜ w)) = ∑ i, ∑ j,
        ((if i = j then p else 0) + mulPoly n j (derivPoly n i p)) ⊗ₜ[K]
          (ExteriorAlgebra.ι K (x i) * CliffordAlgebra.contractLeft (ξ j) w) := by
      rw [Finset.sum_comm]
      simp only [koszul, koszulHomotopy, LinearMap.sum_apply, map_sum, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply, derivPoly_mulPoly]
    have h2 : koszulHomotopy ξ n (koszul x n (p ⊗ₜ w)) = ∑ i, ∑ j,
        mulPoly n j (derivPoly n i p) ⊗ₜ[K] ((if j = i then (1 : K) else 0) • w -
          ExteriorAlgebra.ι K (x i) * CliffordAlgebra.contractLeft (ξ j) w) := by
      simp only [koszul, koszulHomotopy, LinearMap.sum_apply, map_sum, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, hξ]
    have h3 : ∀ i, (∑ j, ((if i = j then p else 0) + mulPoly n j (derivPoly n i p)) ⊗ₜ[K]
          (ExteriorAlgebra.ι K (x i) * CliffordAlgebra.contractLeft (ξ j) w)) +
        ∑ j, mulPoly n j (derivPoly n i p) ⊗ₜ[K] ((if j = i then (1 : K) else 0) • w -
          ExteriorAlgebra.ι K (x i) * CliffordAlgebra.contractLeft (ξ j) w) =
        p ⊗ₜ wedgeContract x ξ i w + mulPoly n i (derivPoly n i p) ⊗ₜ w := fun i ↦ by
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single i (fun j _ hj ↦ ?_)
        fun h ↦ absurd (Finset.mem_univ i) h]
      · rw [if_pos rfl, if_pos rfl, one_smul, add_tmul, add_assoc, ← tmul_add, add_sub_cancel]
        rfl
      · rw [if_neg hj.symm, if_neg hj, zero_smul, zero_add, ← tmul_add, add_sub_cancel, tmul_zero]
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ h3 i,
      Finset.sum_add_distrib, ← tmul_sum, ← sum_tmul, sum_mulPoly_derivPoly, LinearMap.lTensor_tmul,
      LinearMap.add_apply, LinearMap.sum_apply, tmul_add, Module.End.natCast_apply,
      ← Nat.cast_smul_eq_nsmul K, tmul_smul, smul_tmul']
    exact add_comm _ _

omit [Fintype J] in
/-- The factors are idempotent. -/
theorem wedgeContract_mul_self (j : J) :
    wedgeContract x ξ j * wedgeContract x ξ j = wedgeContract x ξ j := by
  refine LinearMap.ext fun w ↦ ?_
  change ExteriorAlgebra.ι K (x j) * CliffordAlgebra.contractLeft (ξ j) (ExteriorAlgebra.ι K (x j) *
    CliffordAlgebra.contractLeft (ξ j) w) = _
  rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, hξ, if_pos rfl, one_smul,
    CliffordAlgebra.contractLeft_contractLeft, mul_zero, sub_zero]
  rfl

omit [Fintype J] in
/-- The factors commute. -/
theorem commute_wedgeContract (i j : J) :
    Commute (wedgeContract x ξ i) (wedgeContract x ξ j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  refine LinearMap.ext fun w ↦ ?_
  change ExteriorAlgebra.ι K (x i) * CliffordAlgebra.contractLeft (ξ i) (ExteriorAlgebra.ι K (x j) *
    CliffordAlgebra.contractLeft (ξ j) w) = ExteriorAlgebra.ι K (x j) *
      CliffordAlgebra.contractLeft (ξ j) (ExteriorAlgebra.ι K (x i) *
        CliffordAlgebra.contractLeft (ξ i) w)
  rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, hξ,
    hξ, if_neg h, if_neg h.symm, zero_smul, zero_smul, zero_sub, zero_sub, mul_neg, mul_neg,
    ← mul_assoc, ← mul_assoc, CliffordAlgebra.contractLeft_comm, mul_neg, neg_neg, ← neg_mul]
  exact congrArg (· * _) (neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _)).symm

/-- The sum of the homotopy formula is invertible. -/
theorem bijective_lTensor_add_sum_wedgeContract [CharZero K] (n : ℕ) (M : Type*) [AddCommGroup M]
    [Module K M] : Function.Bijective
      ((((n + 1 : ℕ) : End K (ExteriorAlgebra K L)) + ∑ j, wedgeContract x ξ j).lTensor M) := by
  have h := (Module.End.isUnit_iff _).1 (isUnit_natCast_add_sum (K := K) Finset.univ
    (fun j _ ↦ wedgeContract_mul_self hξ j) (fun i _ j _ ↦ commute_wedgeContract hξ i j)
    n.succ_ne_zero)
  exact (LinearEquiv.lTensor M (LinearEquiv.ofBijective _ h)).bijective

end Dual

omit [Fintype J] in
/-- Partial derivatives commute. -/
theorem derivPoly_comm (n : ℕ) (i j : J) (p : Poly K J (n + 2)) :
    derivPoly n j (derivPoly (n + 1) i p) = derivPoly n i (derivPoly (n + 1) j p) := by
  classical
  have h : ⁅pderiv (R := K) j, pderiv i⁆ = 0 := derivation_ext fun k ↦ by
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have h1 := DFunLike.congr_fun h (p : MvPolynomial J K)
  rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at h1
  exact Subtype.ext h1

/-- The square of the Koszul differential is zero. -/
theorem koszul_koszul [CharZero K] (x : J → L) (n : ℕ)
    (z : Poly K J (n + 2) ⊗[K] ExteriorAlgebra K L) : koszul x n (koszul x (n + 1) z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_zero]
  | tmul p w =>
    have h : koszul x n (koszul x (n + 1) (p ⊗ₜ w)) = ∑ i, ∑ j,
        derivPoly n j (derivPoly (n + 1) i p) ⊗ₜ[K]
          (ExteriorAlgebra.ι K (x j) * (ExteriorAlgebra.ι K (x i) * w)) := by
      simp only [koszul, LinearMap.sum_apply, map_sum, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply]
    have h2 : (2 : K) • koszul x n (koszul x (n + 1) (p ⊗ₜ w)) = 0 := by
      rw [two_smul, h]
      nth_rw 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [derivPoly_comm n i j, ← tmul_add, ← mul_assoc, ← mul_assoc, ← add_mul,
        ExteriorAlgebra.ι_add_mul_swap, zero_mul, tmul_zero]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **The Koszul complex of linearly independent vectors is exact** in positive degree. -/
theorem exact_koszul [CharZero K] {x : J → L} (hx : LinearIndependent K x) (n : ℕ) :
    Function.Exact (koszul (K := K) x (n + 1)) (koszul x n) := by
  classical
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hx)
  let ξ : J → Dual K L := fun k ↦ Finsupp.lapply k ∘ₗ g
  have hξ (j k : J) : ξ k (x j) = if k = j then 1 else 0 := by
    have h := DFunLike.congr_fun (LinearMap.congr_fun hg (Finsupp.single j 1)) k
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply,
      Finsupp.single_apply] at h
    exact h.trans (if_congr eq_comm rfl rfl)
  refine fun z ↦ ⟨fun hz ↦ ?_, ?_⟩
  · have h1 := koszul_koszulHomotopy_add hξ n z
    rw [hz, map_zero, add_zero] at h1
    obtain ⟨u, hu⟩ := (bijective_lTensor_add_sum_wedgeContract hξ (n + 1) _).2
      (koszulHomotopy ξ (n + 1) z)
    refine ⟨u, (bijective_lTensor_add_sum_wedgeContract hξ n _).1 ?_⟩
    rw [← h1, ← hu, ← koszul_koszulHomotopy_add hξ (n + 1) u, ← koszul_koszulHomotopy_add hξ n,
      map_add, koszul_koszul, koszul_koszul, map_zero, add_zero, zero_add]
  · rintro ⟨u, rfl⟩
    exact koszul_koszul x n u

end FurtherTheory.GinzburgKazhdan.Generation
