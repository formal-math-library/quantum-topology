import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Staircase
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Symmetric functions from the relation of the first variable

The elements `x_j` of a ring act on a module. For the elements of a subgroup of the module, let the
powers `x_j ^ n` be combinations of the smaller ones, with coefficients in the subgroup that do not
depend on `j`. Then the subgroup is stable under the complete symmetric functions of the `x_j`, if
their differences act injectively.

## Main results

* `WebsterWilliamson.Schur.exists_map_eq_completeHom_smul`: the complete symmetric functions.
* `WebsterWilliamson.Schur.isHomogeneous_jtDet`: the degree of a Schur polynomial.
-/

open Polynomial JacobiTrudi

namespace WebsterWilliamson.Schur

variable {n : ℕ}

section Vandermonde

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] {x : Fin n → S}

/-- The powers of different elements are independent. -/
theorem eq_zero_of_sum_pow_smul (hx : ∀ i j, i ≠ j → ∀ m : M, (x i - x j) • m = 0 → m = 0)
    {u : Fin n → M} (h : ∀ j, ∑ l : Fin n, x j ^ (l : ℕ) • u l = 0) (l : Fin n) : u l = 0 := by
  let V := Matrix.vandermonde x
  have hV : V.det • u l = 0 := by
    have h₁ : ∑ i, (V.adjugate * V) l i • u i = 0 := by
      simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.smul_sum]
      exact (congrArg _ (h j)).trans (smul_zero _)
    rw [V.adjugate_mul, Finset.sum_eq_single l (fun i _ hi ↦ by simp [hi.symm]) (by simp)] at h₁
    simpa using h₁
  rw [Matrix.det_vandermonde] at hV
  have key : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) ∈ nonZeroSMulDivisors S M :=
    prod_mem fun i _ ↦ prod_mem fun j hj ↦ hx j i (Finset.mem_Ioi.1 hj).ne'
  exact key _ hV

end Vandermonde

section Stable

variable {S M₁ M₂ : Type*} [CommRing S] [AddCommGroup M₁] [AddCommGroup M₂] [Module S M₂]
  {q : M₁ →+ M₂} {x : Fin n → S}

/-- A subring with the coefficients of `∏ (1 - x_j X)` contains the complete symmetric functions of
the elements `x_j`. -/
theorem completeHom_mem {A : Subring S}
    (h : ∀ r, PowerSeries.coeff r (elemSeries x Finset.univ) ∈ A) (k : ℕ) :
    completeHom x k ∈ A := by
  let E : PowerSeries A := PowerSeries.mk fun r ↦ ⟨_, h r⟩
  have hE : PowerSeries.map A.subtype E = elemSeries x Finset.univ := by
    ext r
    simp [E]
  have hE₀ : PowerSeries.constantCoeff E = 1 := Subtype.ext <| by
    simp [E, elemSeries]
  have h₁ := congrArg (PowerSeries.map A.subtype) (PowerSeries.mul_invOfUnit E 1 hE₀)
  rw [map_mul, map_one, hE] at h₁
  rw [completeHom, ← mul_one (∏ a, geomSeries (x a)), ← h₁, ← mul_assoc,
    prod_geomSeries_mul_elemSeries, one_mul, PowerSeries.coeff_map]
  exact Subtype.prop _

/-- The complete symmetric functions preserve the elements for which the powers `x_j ^ n` are
combinations of the smaller ones, with coefficients that do not depend on `j`. -/
theorem exists_map_eq_completeHom_smul
    (hx : ∀ i j, i ≠ j → ∀ m : M₂, (x i - x j) • m = 0 → m = 0)
    (h : ∀ m, ∃ a : Fin n → M₁, ∀ j, x j ^ n • q m = ∑ l : Fin n, x j ^ (l : ℕ) • q (a l))
    (k : ℕ) (m : M₁) : ∃ m', q m' = completeHom x k • q m := by
  let A : Subring S :=
    { carrier := {s | ∀ m, ∃ m', q m' = s • q m}
      mul_mem' := fun {s t} hs ht m ↦ by
        obtain ⟨m₁, h₁⟩ := ht m
        obtain ⟨m₂, h₂⟩ := hs m₁
        exact ⟨m₂, by rw [h₂, h₁, mul_smul]⟩
      one_mem' := fun m ↦ ⟨m, (one_smul _ _).symm⟩
      add_mem' := fun {s t} hs ht m ↦ by
        obtain ⟨m₁, h₁⟩ := hs m
        obtain ⟨m₂, h₂⟩ := ht m
        exact ⟨m₁ + m₂, by rw [map_add, h₁, h₂, add_smul]⟩
      zero_mem' := fun m ↦ ⟨0, by rw [map_zero, zero_smul]⟩
      neg_mem' := fun {s} hs m ↦ by
        obtain ⟨m₁, h₁⟩ := hs m
        exact ⟨-m₁, by rw [map_neg, h₁, neg_smul]⟩ }
  refine completeHom_mem (A := A) (fun r ↦ ?_) k m
  obtain hr | hr := lt_or_ge n r
  · rw [coeff_elemSeries_eq_zero x _ (by simpa using hr)]
    exact A.zero_mem
  obtain rfl | hr₀ := Nat.eq_zero_or_pos r
  · simp [elemSeries]
  intro m
  obtain ⟨a, ha⟩ := h m
  let P : S[X] := ∏ j, (X - C (x j))
  have hP : P.natDegree < n + 1 :=
    Nat.lt_succ_of_le ((natDegree_prod_X_sub_C_le x Finset.univ).trans_eq (by simp))
  have hP' : P.coeff n = 1 := by
    rw [coeff_prod_X_sub_C x Finset.univ (r := 0) (by simp)]
    simp [elemSeries]
  let l : Fin n := ⟨n - r, by omega⟩
  have key := eq_zero_of_sum_pow_smul hx (u := fun l ↦ q (a l) + P.coeff l • q m) (fun j ↦ by
    have h₁ : P.eval (x j) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [eval_eq_sum_range' hP, Finset.sum_range_succ, hP', one_mul,
      ← Fin.sum_univ_eq_sum_range fun i ↦ P.coeff i * x j ^ i] at h₁
    simp only [smul_add, Finset.sum_add_distrib, ← ha, ← mul_smul]
    rw [← Finset.sum_smul, ← add_smul, add_comm]
    simp only [mul_comm (x j ^ _), h₁, zero_smul]) l
  rw [← coeff_prod_X_sub_C x Finset.univ (r := r) (k := l) (by simp [l]; omega)]
  exact ⟨-a l, by rw [map_neg, neg_eq_iff_add_eq_zero, key]⟩

end Stable

section Degree

variable (R : Type*) [CommRing R]

theorem isHomogeneous_completeHom (k : ℕ) :
    (completeHom (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) k).IsHomogeneous k := by
  have key (s : Finset (Fin n)) (k : ℕ) : (PowerSeries.coeff k
      (∏ j ∈ s, geomSeries (MvPolynomial.X j : MvPolynomial (Fin n) R))).IsHomogeneous k := by
    induction s using Finset.induction_on generalizing k with
    | empty =>
      rw [Finset.prod_empty, PowerSeries.coeff_one]
      split_ifs with h
      · subst h
        exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, PowerSeries.coeff_mul]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp ↦ ?_
      rw [← Finset.mem_antidiagonal.1 hp]
      refine .mul ?_ (ih _)
      rw [geomSeries, PowerSeries.coeff_mk]
      exact MvPolynomial.isHomogeneous_X_pow j p.1
  exact key _ k

theorem isHomogeneous_jtDet {l : ℕ} (b : Fin l → ℕ) :
    (jtDet (completeHom (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)) b).IsHomogeneous
      (∑ i, b i) := by
  rw [jtDet, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [← MvPolynomial.mem_homogeneousSubmodule, Units.smul_def]
  refine zsmul_mem ?_ _
  by_cases h : ∀ i, 0 ≤ (b (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)
  · have hd : ∑ i, b i = ∑ i, ((b (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)).toNat := by
      zify
      simp only [Int.toNat_of_nonneg (h _), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Equiv.sum_comp σ fun i ↦ (b i : ℤ), Equiv.sum_comp σ fun i ↦ ((i : ℕ) : ℤ),
        sub_add_cancel]
    rw [hd]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    rw [Matrix.of_apply, ← Int.toNat_of_nonneg (h i), extend_natCast]
    exact isHomogeneous_completeHom R _
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (extend_of_neg _ hi)]
    exact zero_mem _

end Degree

end WebsterWilliamson.Schur
