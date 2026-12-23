/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallWeights

/-!
# Short roots of a simple Lie algebra

Let `C` be the Cartan datum of a simple Lie algebra, with the form in which the short roots have the
square length two.

* `FurtherNotions.FusionRing.mem_shortRoots_of_rootNorm_eq_two`: every element of the root lattice of
  square length two is a short root.
* `FurtherNotions.FusionRing.eq_highestShortRoot_of_isDominant`: the highest short root is the only one
  whose weight is dominant.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace FurtherNotions.FusionRing

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The square length of an element of the root lattice is even. -/
theorem two_dvd_rootNorm (C : CartanDatum I) (β : I → ℤ) : 2 ∣ C.rootNorm β := by
  classical
  have h (s : Finset I) : 2 ∣ C.rootNorm (∑ i ∈ s, β i • Pi.single i 1) := by
    induction s using Finset.induction_on with
    | empty => simp [C.rootNorm_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, rootNorm_add, rootNorm_smul, rootNorm_single]
      exact dvd_add (dvd_add ((dvd_mul_right 2 _).mul_left _) (dvd_mul_right 2 _)) ih
  have h1 : β = ∑ i, β i • Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1]
  exact h _

/-- The elements of the root lattice different from zero have at least the square length two. -/
theorem two_le_rootNorm (hC : C.IsFiniteType) {β : I → ℤ} (hβ : β ≠ 0) : 2 ≤ C.rootNorm β := by
  have h1 := two_dvd_rootNorm C β
  have h2 := hC β hβ
  omega

/-- An element of the root lattice of square length two has coefficients of one sign. -/
theorem nonneg_or_nonpos_of_rootNorm_eq_two (hC : C.IsFiniteType) {β : I → ℤ}
    (h : C.rootNorm β = 2) : 0 ≤ β ∨ β ≤ 0 := by
  have h1 : β = β⁺ - β⁻ := (posPart_sub_negPart β).symm
  by_contra! h0
  have h2 : β⁺ ≠ 0 := fun h => h0.2 (posPart_eq_zero.1 h)
  have h3 : β⁻ ≠ 0 := fun h => h0.1 (negPart_eq_zero.1 h)
  have h4 : C.form β⁺ (C.toWeight β⁻) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    rw [toWeight_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · have h5 : β⁺ i * β⁻ i = 0 := by
        rw [Pi.posPart_apply, Pi.negPart_apply]
        rcases le_total 0 (β i) with h6 | h6
        · rw [negPart_eq_zero.2 h6, mul_zero]
        · rw [posPart_eq_zero.2 h6, zero_mul]
      refine le_of_eq ?_
      linear_combination (C.d i * C.cartan i i) * h5
    · have h5 : 0 ≤ β⁺ i * (C.d i * β⁻ j) :=
        mul_nonneg (posPart_nonneg β i) (mul_nonneg (Int.natCast_nonneg _) (negPart_nonneg β j))
      have h6 := mul_nonpos_of_nonneg_of_nonpos h5 (C.cartan_nonpos i j hij)
      linarith
  have h5 := C.rootNorm_sub β⁺ β⁻
  rw [← h1, h] at h5
  have h6 := two_le_rootNorm hC h2
  have h7 := two_le_rootNorm hC h3
  omega

/-- **The short roots** are the elements of the root lattice of square length two. -/
theorem mem_shortRoots_of_rootNorm_eq_two (hC : C.IsFiniteType) {β : I → ℤ}
    (h : C.rootNorm β = 2) : β ∈ C.shortRoots := by
  classical
  refine ⟨?_, fun γ hγ => h.trans_le (two_le_rootNorm hC (ne_zero_of_mem_roots hγ))⟩
  wlog hβ : 0 ≤ β generalizing β
  · rw [← neg_neg β]
    refine neg_mem_roots (this (by rw [rootNorm_neg, h]) ?_)
    exact neg_nonneg.2 ((nonneg_or_nonpos_of_rootNorm_eq_two hC h).resolve_left hβ)
  induction hn : (∑ i, β i).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, 0 < β i * C.toWeight β i := by
      by_contra! hall
      have h1 : C.rootNorm β ≤ 0 := Finset.sum_nonpos fun i _ => by
        have h2 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (C.d i)) (hall i)
        linarith
      omega
    have hβi : 0 < β i := (hβ i).lt_of_ne fun h0 => hi.ne (by rw [← h0, Pi.zero_apply, zero_mul])
    have hw : 0 < C.toWeight β i := pos_of_mul_pos_right hi (hβ i)
    have hn' : C.rootNorm (C.rootReflection i β) = 2 := by rw [rootNorm_rootReflection, h]
    rcases nonneg_or_nonpos_of_rootNorm_eq_two hC hn' with h0 | h0
    · rw [← C.rootReflection_rootReflection i β]
      refine C.rootReflection_mem_roots i (ih _ ?_ hn' h0 rfl)
      have h1 : ∑ j, C.rootReflection i β j = ∑ j, β j - C.toWeight β i := by
        simp [rootReflection, Finset.sum_sub_distrib, Pi.single_apply]
      have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h0 j
      omega
    · have h1 : β = β i • Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · simp [hj]
        · have h2 := h0 j
          have h3 := hβ j
          simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero,
            sub_zero, Pi.zero_apply] at h2 h3 ⊢
          exact h2.antisymm h3
      have h2 : β i = 1 := by
        have h3 := C.d_pos i
        rw [h1, rootNorm_smul, rootNorm_single] at h
        nlinarith
      rw [h1, h2, one_smul]
      exact C.single_mem_roots i

/-- **The highest short root** is the only short root whose weight is dominant. -/
theorem eq_highestShortRoot_of_isDominant (hC : C.IsSimple) {β : I → ℤ} (h : C.rootNorm β = 2)
    (hβ : C.IsDominant (C.toWeight β)) : C.highestShortRoot = β := by
  classical
  have hφ := hC.1.isGreatest_highestShortRoot hC.2.1
  have h1 := sub_nonneg.2 (hφ.2 (mem_shortRoots_of_rootNorm_eq_two hC.1 h))
  have h2 := C.form_nonneg h1 hβ
  have h3 := C.rootNorm_add (C.highestShortRoot - β) β
  rw [sub_add_cancel, hC.rootNorm_highestShortRoot, h] at h3
  refine sub_eq_zero.1 (hC.1.eq_zero_of_rootNorm_eq_zero ?_)
  have h4 := hC.1.rootNorm_nonneg (C.highestShortRoot - β)
  omega

end FurtherNotions.FusionRing
