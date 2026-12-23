/-
Sums over numbered edges as sums over partitions.
-/
import Canon.Lemmas.GopakumarVafa.OneLegPairing
import Canon.Lemmas.Homfly.TorusKnot.QSeries
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Sums over numbered edges

Divided by `e!`, the sum over `e` numbered edges with degrees of total `n` of a function of the
multiset of the degrees is the sum over the partitions of `n` with the product of the
`c_k^(m_k) / m_k!`.

## Main results

* `Homfly.TorusKnot.sum_tuples_eq_sum_cycleTypes`: the sum over partitions.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction

namespace Homfly.TorusKnot

/-- The multiplicities of the degrees of numbered edges, a degree being one more than its datum. -/
def tupleType {N e : ℕ} (d : Fin e → Fin N) : ℕ →₀ ℕ :=
  ∑ x, Finsupp.single (d x : ℕ) 1

/-- The total degree. -/
theorem weight_tupleType {N e : ℕ} (d : Fin e → Fin N) :
    Finsupp.weight partWeight (tupleType d) = ∑ x, ((d x : ℕ) + 1) := by
  simp [tupleType, map_sum, Finsupp.weight_single, partWeight]

variable {A : Type*} [CommRing A] [Algebra ℚ A] {N : ℕ}

omit [Algebra ℚ A] in
/-- The fibres of the multiplicities, weighted. -/
theorem sum_filter_tupleType (c : Fin N → A) {e : ℕ} (ν : ℕ →₀ ℕ) :
    ∑ d : Fin e → Fin N with tupleType d = ν, ∏ x, c (d x) =
      if (∀ j ∈ ν.support, j < N) ∧ ν.degree = e then
        (Nat.multinomial univ (fun k : Fin N => ν k) : A) * ∏ k : Fin N, c k ^ ν k else 0 := by
  classical
  have h := congrArg (MvPolynomial.coeff ν)
    (sum_pow_eq_sum_piAntidiag (univ : Finset (Fin N))
      (fun k => monomial (Finsupp.single (k : ℕ) 1) (c k)) e)
  have hmon : ∀ k : Fin N → ℕ,
      ∏ i : Fin N, (monomial (Finsupp.single (i : ℕ) 1) (c i)) ^ k i =
        monomial (∑ i : Fin N, Finsupp.single (i : ℕ) (k i)) (∏ i : Fin N, c i ^ k i) := fun k => by
    simp only [monomial_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [monomial_sum_index, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [C_mul_monomial, mul_one]
  rw [Fintype.sum_pow] at h
  simp only [hmon, ← map_natCast (C : A →+* MvPolynomial ℕ A), C_mul_monomial, coeff_sum] at h
  have hprod : ∀ d : Fin e → Fin N, ∏ x, monomial (Finsupp.single (d x : ℕ) 1) (c (d x)) =
      monomial (tupleType d) (∏ x, c (d x)) := fun d => by
    rw [tupleType, monomial_sum_index, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [C_mul_monomial, mul_one]
  simp only [hprod, coeff_monomial] at h
  rw [sum_filter, h]
  have hk : ∀ k : Fin N → ℕ, ∀ j : Fin N,
      (∑ i : Fin N, Finsupp.single (i : ℕ) (k i)) (j : ℕ) = k j := fun k j => by
    rw [Finsupp.finsetSum_apply, sum_eq_single j (fun i _ hi => Finsupp.single_eq_of_ne
      fun h' => hi (Fin.ext h'.symm)) (fun h' => absurd (mem_univ j) h'), Finsupp.single_eq_same]
  split_ifs with hν
  · have hsum : ∑ i : Fin N, Finsupp.single (i : ℕ) (ν i) = ν := by
      ext j
      by_cases hj : j < N
      · exact hk (fun i => ν i) ⟨j, hj⟩
      · rw [Finsupp.finsetSum_apply]
        refine (sum_eq_zero fun (i : Fin N) _ => ?_).trans
          (Finsupp.notMem_support_iff.1 fun h' => hj (hν.1 j h')).symm
        exact Finsupp.single_eq_of_ne fun h' => hj (h' ▸ i.isLt)
    have hdeg : ∑ k : Fin N, ν k = e := by
      rw [← hν.2]
      conv_rhs => rw [← hsum, map_sum]
      simp
    rw [sum_eq_single (fun k : Fin N => ν k) (fun k _ hne => if_neg fun h' =>
      hne (funext fun j => by rw [← hk k j, h'])) (fun h' => absurd (mem_piAntidiag.2
        ⟨hdeg, fun i _ => mem_univ i⟩) h'), if_pos hsum]
  · refine sum_eq_zero fun k hk' => if_neg fun h' => hν ⟨fun j hj => ?_, ?_⟩
    · by_contra hj'
      rw [← h', Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hj
      exact hj (sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (show j ≠ (i : ℕ) by omega))
    · rw [← h', map_sum]
      simpa using (mem_piAntidiag.1 hk').1

/-- **Numbered edges as partitions.** -/
theorem sum_tuples_eq_sum_cycleTypes (c : Fin N → A) (Φ : (ℕ →₀ ℕ) → A) {n : ℕ} (hn : n ≤ N) :
    ∑ e ∈ range (n + 1), algebraMap ℚ A (e.factorial : ℚ)⁻¹ *
        ∑ d : Fin e → Fin N with ∑ x, ((d x : ℕ) + 1) = n, (∏ x, c (d x)) * Φ (tupleType d) =
      ∑ ν ∈ cycleTypes n,
        algebraMap ℚ A (∏ k : Fin N, ((ν k).factorial : ℚ)⁻¹) * (∏ k : Fin N, c k ^ ν k) * Φ ν := by
  classical
  have hsupp : ∀ ν ∈ cycleTypes n, ∀ j ∈ ν.support, j < N := fun ν hν j hj => by
    have h := Finsupp.le_weight partWeight (show partWeight j ≠ 0 from Nat.succ_ne_zero j)
    have h2 : 1 ≤ ν j := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
    have h3 := Finsupp.weight_apply partWeight ν
    rw [mem_cycleTypes.1 hν] at h3
    have h4 : ν j • partWeight j ≤ n := by
      rw [h3, Finsupp.sum]
      exact single_le_sum (f := fun i => ν i • partWeight i) (fun _ _ => Nat.zero_le _) hj
    have h5 : partWeight j ≤ ν j • partWeight j := Nat.le_mul_of_pos_left _ h2
    simp only [partWeight] at h5 h4
    omega
  have hdeg : ∀ ν ∈ cycleTypes n, ν.degree ∈ range (n + 1) := fun ν hν => by
    rw [mem_range, Nat.lt_succ_iff, ← mem_cycleTypes.1 hν, Finsupp.degree_apply,
      Finsupp.weight_apply, Finsupp.sum]
    exact sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos i)
  have hstep : ∀ e, ∑ d : Fin e → Fin N with ∑ x, ((d x : ℕ) + 1) = n,
      (∏ x, c (d x)) * Φ (tupleType d) = ∑ ν ∈ cycleTypes n,
        (∑ d : Fin e → Fin N with tupleType d = ν, ∏ x, c (d x)) * Φ ν := fun e => by
    simp only [← weight_tupleType]
    rw [← sum_fiberwise_of_maps_to (g := tupleType) (t := cycleTypes n)
      (fun d hd => mem_cycleTypes.2 (mem_filter.1 hd).2)]
    refine sum_congr rfl fun ν hν => ?_
    rw [filter_filter, sum_mul]
    refine sum_congr (filter_congr fun d _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩) fun d hd => ?_
    · rw [h, mem_cycleTypes.1 hν]
    · rw [(mem_filter.1 hd).2]
  simp only [hstep, mul_sum, sum_filter_tupleType]
  rw [sum_comm]
  refine sum_congr rfl fun ν hν => ?_
  rw [sum_eq_single ν.degree (fun e _ he => by rw [if_neg fun h => he h.2.symm]; ring)
    (fun h => absurd (hdeg ν hν) h), if_pos ⟨hsupp ν hν, rfl⟩]
  have hm : (Nat.multinomial univ (fun k : Fin N => ν k) : ℚ) * ∏ k : Fin N, ((ν k).factorial : ℚ) =
      (ν.degree.factorial : ℚ) := by
    rw [mul_comm, ← Nat.cast_prod, ← Nat.cast_mul, Nat.multinomial_spec]
    congr 2
    rw [Finsupp.degree_apply]
    refine (sum_bij_ne_zero (fun j _ _ => (⟨j, hsupp ν hν j ‹_›⟩ : Fin N)) (fun _ _ _ => mem_univ _)
      (fun _ _ _ _ _ _ h => congrArg Fin.val h) (fun k _ hk => ⟨k, Finsupp.mem_support_iff.2 hk, hk,
        rfl⟩) fun _ _ _ => rfl).symm
  have hA : algebraMap ℚ A (ν.degree.factorial : ℚ)⁻¹ *
      (Nat.multinomial univ (fun k : Fin N => ν k) : A) =
      algebraMap ℚ A (∏ k : Fin N, ((ν k).factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, prod_inv_distrib]
    congr 1
    have h0 : (∏ k : Fin N, ((ν k).factorial : ℚ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun k _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h1 : (Nat.multinomial univ (fun k : Fin N => ν k) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
    rw [← hm]
    field_simp
  linear_combination ((∏ k : Fin N, c k ^ ν k) * Φ ν) * hA

end Homfly.TorusKnot
