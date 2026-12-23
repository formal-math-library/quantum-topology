/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.AdamsExpansion

/-!
# A recurrence for the characters of the multiples of a weight

The exponentials of the weights of an orbit of the Weyl group are the roots of a polynomial with
invariant coefficients and constant term `± 1`.  By Weyl's formula the characters of the multiples
of a weight satisfy the recurrence with this polynomial, so each of them is a combination of the
later ones with invariant coefficients, and in particular the first one, which is `1`.

## Main results

* `FurtherProofs.CoherentStates.sum_coeff_orbitPolynomial_mul`: the recurrence;
* `FurtherProofs.CoherentStates.exists_sum_mul_weylCharacter_eq_one`: the unit ideal.
-/

open QuantumGroup Polynomial

noncomputable section

namespace FurtherProofs.CoherentStates

variable {I : Type*} (C : CartanDatum I)

/-- The action of an element of the Weyl group on the group ring of the weights. -/
def weylHom (w : C.weylGroup) : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))

/-- The invariants of the Weyl group in the group ring of the weights. -/
def invariants : Subring (AddMonoidAlgebra ℤ (I → ℤ)) :=
  ⨅ w : C.weylGroup, (weylHom C w).eqLocus (RingHom.id _)

variable {C}

/-- An element is invariant if each element of the Weyl group fixes it. -/
theorem mem_invariants {f : AddMonoidAlgebra ℤ (I → ℤ)} :
    f ∈ invariants C ↔ ∀ w, weylHom C w f = f := by
  simp [invariants, Subring.mem_iInf]

/-- The Weyl group moves the exponentials. -/
theorem weylHom_single (w : C.weylGroup) (x : I → ℤ) (a : ℤ) :
    weylHom C w (.single x a) = .single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x) a :=
  AddMonoidAlgebra.mapDomain_single

variable [Fintype C.weylGroup]

variable (C) in
/-- The polynomial whose roots are the exponentials of the orbit of a weight. -/
def orbitPolynomial (l : I → ℤ) : (AddMonoidAlgebra ℤ (I → ℤ))[X] :=
  ∏ w : C.weylGroup, (X - Polynomial.C (.single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) l) 1))

/-- The exponentials of the orbit are roots. -/
theorem eval_orbitPolynomial (l : I → ℤ) (w : C.weylGroup) :
    (orbitPolynomial C l).eval (.single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) l) 1) = 0 := by
  rw [orbitPolynomial, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp)

/-- The coefficients are invariant. -/
theorem coeff_orbitPolynomial_mem (l : I → ℤ) (k : ℕ) :
    (orbitPolynomial C l).coeff k ∈ invariants C := by
  refine mem_invariants.2 fun w => ?_
  rw [← coeff_map]
  congr 1
  rw [orbitPolynomial, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, weylHom_single]
  exact Fintype.prod_equiv (Equiv.mulLeft w) _ _ fun u => rfl

/-- The degree is the order of the Weyl group. -/
theorem natDegree_orbitPolynomial (l : I → ℤ) :
    (orbitPolynomial C l).natDegree = Fintype.card C.weylGroup :=
  natDegree_prod_of_monic _ _ (fun w _ => monic_X_sub_C _) |>.trans (by simp)

/-- The sum of an orbit of weights is zero. -/
theorem sum_apply_eq_zero (l : I → ℤ) :
    ∑ w : C.weylGroup, (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) l = 0 := by
  funext i
  set x := ∑ w : C.weylGroup, (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) l
  have h : C.simpleReflection i x = x := by
    rw [← C.simpleReflectionEquiv_apply, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨_, C.simpleReflectionEquiv_mem i⟩) _ _ fun u => rfl
  have h1 := congrFun h i
  simp only [CartanDatum.simpleReflection, CartanDatum.simpleRoot, Pi.sub_apply, Pi.smul_apply,
    C.cartan_diag, smul_eq_mul] at h1
  simp only [Pi.zero_apply]
  omega

/-- The constant term is a sign. -/
theorem coeff_zero_orbitPolynomial (l : I → ℤ) :
    (orbitPolynomial C l).coeff 0 = (-1) ^ Fintype.card C.weylGroup := by
  have h : ∏ w : C.weylGroup, (.single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) l) 1 :
      AddMonoidAlgebra ℤ (I → ℤ)) = 1 := by
    refine (map_prod (AddMonoidAlgebra.of ℤ (I → ℤ))
      (fun w : C.weylGroup => Multiplicative.ofAdd ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) l)) _).symm.trans ?_
    rw [← ofAdd_sum, sum_apply_eq_zero, ofAdd_zero, map_one]
  rw [coeff_zero_eq_eval_zero, orbitPolynomial, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg, h, mul_one, Finset.card_univ]

variable [Fintype I]

/-- **The recurrence**: the characters of an arithmetic progression of weights. -/
theorem sum_coeff_orbitPolynomial_mul (hC : C.IsFiniteType) (l x : I → ℤ) :
    ∑ k ∈ Finset.range (Fintype.card C.weylGroup + 1),
      (orbitPolynomial C l).coeff k * C.weylCharacter (x + k • l) = 0 := by
  refine (mul_eq_zero_iff_left hC.weylAlternant_rho_ne_zero).1 ?_
  rw [Finset.mul_sum]
  have h : ∀ k : ℕ, C.weylAlternant C.rho * ((orbitPolynomial C l).coeff k *
      C.weylCharacter (x + k • l)) = ∑ w : C.weylGroup,
        .single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (x + C.rho))
          ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
        ((orbitPolynomial C l).coeff k * .single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) l) 1 ^ k) :=
    fun k => by
      rw [mul_left_comm, hC.weylAlternant_rho_mul_weylCharacter, CartanDatum.weylAlternant,
        finsum_eq_sum_of_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_left_comm, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow,
        mul_one, ← map_nsmul, ← map_add, add_right_comm]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_comm]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [← Finset.mul_sum, ← natDegree_orbitPolynomial l, ← eval_eq_sum_range, eval_orbitPolynomial,
    mul_zero]

/-- A character of the progression is a combination of the later ones. -/
theorem weylCharacter_mem_span (hC : C.IsFiniteType) (l : I → ℤ) (N m n : ℕ) (h : N < n + m) :
    C.weylCharacter (n • l) ∈ Submodule.span (invariants C)
      ((fun n : ℕ => C.weylCharacter (n • l)) '' Set.Ioi N) := by
  induction m generalizing n with
  | zero => exact Submodule.subset_span ⟨n, h, rfl⟩
  | succ m ih =>
    have h1 := sum_coeff_orbitPolynomial_mul hC l (n • l)
    rw [Finset.sum_range_succ', coeff_zero_orbitPolynomial, zero_smul, add_zero, add_comm,
      add_eq_zero_iff_eq_neg] at h1
    have h2 : C.weylCharacter (n • l) = (-1 : invariants C) ^ Fintype.card C.weylGroup •
        -∑ k ∈ Finset.range (Fintype.card C.weylGroup),
          (⟨_, coeff_orbitPolynomial_mem l (k + 1)⟩ : invariants C) •
            C.weylCharacter ((n + (k + 1)) • l) := by
      simp only [add_smul n, Subring.smul_def, smul_eq_mul, ← h1]
      rw [← mul_assoc]
      simp [← mul_pow]
    rw [h2]
    exact Submodule.smul_mem _ _ (neg_mem (sum_mem fun k _ => Submodule.smul_mem _ _
      (ih _ (by omega))))

omit [Fintype C.weylGroup] in
/-- **The unit ideal**: the number one is a combination of the characters of large multiples of a
weight, with invariant coefficients. -/
theorem exists_sum_mul_weylCharacter_eq_one (hC : C.IsFiniteType) (l : I → ℤ) (N : ℕ) :
    ∃ (s : Finset ℕ) (f : ℕ → invariants C), (∀ m ∈ s, N < m) ∧
      ∑ m ∈ s, (f m : AddMonoidAlgebra ℤ (I → ℤ)) * C.weylCharacter (m • l) = 1 := by
  have := hC.finite_weylGroup
  have := Fintype.ofFinite C.weylGroup
  have h0 : C.weylCharacter 0 = 1 :=
    C.weylCharacter_eq_of_weylAlternant_mul_eq hC.weylAlternant_rho_ne_zero (by
      rw [mul_one, zero_add])
  have h := weylCharacter_mem_span hC l N (N + 1) 0 (by omega)
  rw [zero_smul, h0] at h
  obtain ⟨f, hf, h1⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 h
  exact ⟨f.support, f, fun m hm => hf hm, h1⟩

end FurtherProofs.CoherentStates
