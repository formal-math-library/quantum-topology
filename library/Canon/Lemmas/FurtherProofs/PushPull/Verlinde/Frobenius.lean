/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Basis
import Canon.Lemmas.Frobenius.OfTrace
import Canon.Lemmas.Frobenius.StateSumMaps

/-!
# The Verlinde ring as a Frobenius algebra over the integers

Let `C` be the Cartan datum of a simple Lie algebra and `k` a level.  The classes of the weights
of level `k` are a basis of the Verlinde ring over `ℤ`.  The counit of the complexified ring is
the coefficient of the class of the vacuum, so it takes integral values on the ring, and the form
`(u, v) ↦ ε (u v)` is unimodular: the basis dual to the classes is that of their conjugates.  The
handle element has the value `θ_σ⁻¹` at `σ`.

* `Verlinde.classBasis`: the basis of the classes.
* `Verlinde.exists_bijective_mul_compr₂`: the integral counit and the unimodular form.
* `Verlinde.handleElement_apply`: the values of the handle element.
* `Verlinde.counit_handleElement_pow`: the Verlinde numbers.
-/

noncomputable section

namespace Verlinde

open QuantumGroup QuantumGroup.CartanDatum Module
open scoped TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- The class of a weight of level `k`, as an element of the Verlinde ring. -/
def ringClass (x : {σ // σ ∈ levelWeights C k}) : ring C k :=
  ⟨simpleClass C k x, Subring.subset_closure ⟨x, x.2, rfl⟩⟩

variable (hC : C.IsSimple)

include hC

/-- The counit of the product of a class and the conjugate of a class. -/
theorem counit_simpleClass_mul_conjClass (x y : {σ // σ ∈ levelWeights C k}) :
    Coalgebra.counit (R := ℂ) (simpleClass C k x * conjClass C k y) = if x = y then 1 else 0 := by
  rw [LevelWeights.counit_eq_sum, ← sum_projectorTrace_mul_conj hC]
  rfl

/-- The counit of the product of a sum of classes and the conjugate of a class. -/
theorem counit_sum_mul_conjClass (c : {σ // σ ∈ levelWeights C k} → ℤ)
    (y : {σ // σ ∈ levelWeights C k}) :
    Coalgebra.counit (R := ℂ) ((∑ x, c x • simpleClass C k x) * conjClass C k y) = c y := by
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_zsmul,
    counit_simpleClass_mul_conjClass hC, smul_ite, smul_zero, zsmul_one]
  simp

omit hC in
/-- The values of a sum of classes. -/
theorem coe_sum_smul_ringClass (c : {σ // σ ∈ levelWeights C k} → ℤ) :
    ((∑ x, c x • ringClass x : ring C k) : CommFrobAlgCat.ofTraces
      fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) =
      ∑ x, c x • simpleClass C k x := by
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

/-- **The classes of the weights of level `k` are a basis of the Verlinde ring.** -/
def classBasis : Basis {σ // σ ∈ levelWeights C k} ℤ (ring C k) :=
  Basis.mk (v := ringClass)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc y
      have h1 := counit_sum_mul_conjClass hC c y
      rw [← coe_sum_smul_ringClass, hc] at h1
      simpa using h1.symm)
    (by
      rintro u -
      obtain ⟨c, hc⟩ := (mem_ring_iff_exists_sum hC u.1).1 u.2
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, Subtype.ext ?_⟩
      rw [coe_sum_smul_ringClass, hc])

/-- The members of the basis are the classes. -/
theorem classBasis_apply (x : {σ // σ ∈ levelWeights C k}) :
    classBasis hC x = ringClass x :=
  Basis.mk_apply _ _ x

/-- The coefficient of a class. -/
theorem classBasis_repr_apply (u : ring C k) (y : {σ // σ ∈ levelWeights C k}) :
    ((classBasis hC).repr u y : ℂ) =
      Coalgebra.counit (R := ℂ) (u.1 * conjClass C k y) := by
  conv_rhs => rw [← (classBasis hC).sum_repr u]
  simp only [classBasis_apply]
  rw [coe_sum_smul_ringClass, counit_sum_mul_conjClass hC]

/-- The conjugate of a class of level `k`, as an element of the Verlinde ring. -/
def ringConjClass (x : {σ // σ ∈ levelWeights C k}) : ring C k :=
  ⟨conjClass C k x, conjClass_mem_ring hC x⟩

omit [DecidableEq I] in
/-- The zero weight has level `k`. -/
theorem zero_mem_levelWeights : (0 : I → ℤ) ∈ levelWeights C k :=
  (mem_levelWeights_iff_mem_alcove hC 0).2
    (hC.zero_mem_alcove (fun h => absurd (dvd_mul_right _ _) h) fun _ => by
      rw [Nat.mul_div_cancel_left _ hC.2.1.lacingNumber_pos]
      exact Nat.le_add_left _ _)

/-- The class of the vacuum is the unit. -/
theorem conjClass_zero : conjClass C k 0 = 1 := by
  funext σ
  have h := simpleClass_mul_alternant hC 0 σ
  have hne := AlcoveComplex.alternant_rho_ne_zero hC
    ((AlcoveComplex.mem_alcove_iff_forall_wallValue_pos hC _).1
      ((mem_levelWeights_iff_mem_alcove hC _).1 σ.2))
  rw [zero_add] at h
  exact (congrArg (starRingEnd ℂ) (mul_eq_right₀ hne |>.1 h)).trans (map_one _)

/-- **The integral counit.**  The counit of the complexified Verlinde ring takes integral values
on the ring, and the form of the counit is unimodular. -/
theorem exists_bijective_mul_compr₂ :
    ∃ ε : ring C k →ₗ[ℤ] ℤ, (∀ u, (ε u : ℂ) = Coalgebra.counit (R := ℂ) u.1) ∧
      Function.Bijective ((LinearMap.mul ℤ (ring C k)).compr₂ ε) := by
  let ε : ring C k →ₗ[ℤ] ℤ := (classBasis hC).coord ⟨0, zero_mem_levelWeights hC⟩
  have hε : ∀ u, (ε u : ℂ) = Coalgebra.counit (R := ℂ) u.1 := fun u => by
    rw [Basis.coord_apply, classBasis_repr_apply, conjClass_zero hC, mul_one]
  have hdual : ∀ u y, ε (u * ringConjClass hC y) = (classBasis hC).repr u y := fun u y => by
    have h : (ε (u * ringConjClass hC y) : ℂ) = ((classBasis hC).repr u y : ℂ) := by
      rw [hε, classBasis_repr_apply]
      rfl
    exact_mod_cast h
  refine ⟨ε, hε, (injective_iff_map_eq_zero _).2 fun u hu => ?_, fun φ => ?_⟩
  · refine (classBasis hC).ext_elem fun y => ?_
    rw [← hdual, map_zero]
    exact LinearMap.congr_fun hu (ringConjClass hC y)
  · refine ⟨∑ x, φ (classBasis hC x) • ringConjClass hC x, (classBasis hC).ext fun y => ?_⟩
    change ε ((∑ x, φ (classBasis hC x) • ringConjClass hC x) * classBasis hC y) = _
    rw [mul_comm, Finset.mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, hdual, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ y)]

/-- **Orthogonality of the columns.**  The values of the classes at two weights are orthogonal,
and the square norm at `σ` is `θ_σ⁻¹`. -/
theorem sum_conjClass_mul_simpleClass (σ τ : {σ // σ ∈ levelWeights C k}) :
    ∑ x : {σ // σ ∈ levelWeights C k}, conjClass C k x σ * simpleClass C k x τ =
      if σ = τ then (projectorTrace C k σ : ℂ)⁻¹ else 0 := by
  let M : Matrix {σ // σ ∈ levelWeights C k} {σ // σ ∈ levelWeights C k} ℂ :=
    Matrix.of fun x σ => simpleClass C k x σ
  let N : Matrix {σ // σ ∈ levelWeights C k} {σ // σ ∈ levelWeights C k} ℂ :=
    Matrix.of fun σ x => (projectorTrace C k σ : ℂ) * conjClass C k x σ
  have h1 : M * N = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, ← sum_projectorTrace_mul_conj hC x y]
    exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _
  have h3 : N * M = 1 := mul_eq_one_comm.1 h1
  have h2 := congrFun (congrFun h3 σ) τ
  have hσ : (projectorTrace C k σ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (LevelWeights.projectorTrace_pos C k σ.2).ne'
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  refine mul_left_cancel₀ hσ ?_
  rw [Finset.mul_sum, mul_ite, mul_zero, mul_inv_cancel₀ hσ, ← h2]
  exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

section Coalgebra

variable [Coalgebra ℤ (ring C k)] [FrobeniusAlgebra ℤ (ring C k)]
  (hε : ∀ u : ring C k, ((Coalgebra.counit (R := ℤ) u : ℤ) : ℂ) = Coalgebra.counit (R := ℂ) u.1)

include hε

/-- The coproduct of the Verlinde ring with the integral counit. -/
theorem comul_eq_sum (u : ring C k) :
    (Coalgebra.comul u : ring C k ⊗[ℤ] ring C k) =
      ∑ x, (u * ringConjClass hC x) ⊗ₜ[ℤ] ringClass x := by
  refine FrobeniusAlgebra.comul_apply_of_copairing Finset.univ (ringConjClass hC) ringClass
    (fun a => ?_) u
  conv_rhs => rw [← (classBasis hC).sum_repr a]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ((Coalgebra.counit (R := ℤ) (a * ringConjClass hC x) : ℤ) : ℂ) =
      ((classBasis hC).repr a x : ℂ) := by
    rw [hε, classBasis_repr_apply]
    rfl
  rw [classBasis_apply, (by exact_mod_cast h :
    (Coalgebra.counit (R := ℤ) (a * ringConjClass hC x) : ℤ) = (classBasis hC).repr a x)]

/-- **The values of the handle element** are the inverses of the values of the projectors. -/
theorem handleElement_apply (σ : {σ // σ ∈ levelWeights C k}) :
    (FrobeniusAlgebra.handleElement ℤ (ring C k)).1 σ = (projectorTrace C k σ : ℂ)⁻¹ := by
  have h := sum_conjClass_mul_simpleClass hC σ σ
  rw [if_pos rfl] at h
  rw [FrobeniusAlgebra.handleElement, comul_eq_sum hC hε, map_sum, ← h,
    AddSubmonoidClass.coe_finsetSum]
  refine (Finset.sum_apply σ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [LinearMap.mul'_apply, one_mul]
  rfl

/-- **The Verlinde numbers** are the values of the counit at the powers of the handle element. -/
theorem counit_handleElement_pow (g : ℕ) :
    ((Coalgebra.counit (R := ℤ) (FrobeniusAlgebra.handleElement ℤ (ring C k) ^ g) : ℤ) : ℂ) =
      number C k g := by
  rw [hε, LevelWeights.counit_eq_sum, LevelWeights.number_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← handleElement_apply hC hε σ]
  rfl

end Coalgebra

end Verlinde
