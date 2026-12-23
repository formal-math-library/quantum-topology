/-
Uniqueness of coordinates from triangular tests.
-/
import Canon.Hadic.Basic
import Canon.Lemmas.Hadic.Sum
import Canon.Lemmas.Hadic.PowerSeries
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite

/-!
# Uniqueness of coordinates from triangular tests

A criterion for the vanishing of the coefficients of a convergent combination with sum `0` of
a family indexed by triples, the last index being a multi-exponent: it suffices to have, for
every pair of the first two indices, linear forms that are triangular in a degree of the
second index and that evaluate the multi-exponent on a Zariski dense set of integer points.

## Main results

* `Hadic.hasSum_of_forall_hasSum_fst`: a family on a product which vanishes outside finitely
  many first indices is summed by summing over the second index first.
* `Hadic.eq_zero_of_forall_hasSum_prod_zero`: a `0`-convergent family of power series indexed
  by multi-exponents whose combinations with the monomials of all large integer points have
  sum `0` is the zero family.
* `Hadic.eq_zero_of_hasSum_zero_of_tests`: the criterion.
-/

open PowerSeries

namespace Hadic

/-- Summation over a product in two steps.  If the family `f` on `ι × κ` vanishes outside
the finitely many first indices of `T`, and for every `i` in `T` the family `f (i, ·)` has sum
`s i`, then `f` has sum `∑ i ∈ T, s i`. -/
theorem hasSum_of_forall_hasSum_fst (k : Type*) [CommRing k] {W : Type*} [AddCommGroup W]
    [Module k⟦X⟧ W] {ι κ : Type*} (T : Finset ι) (f : ι × κ → W)
    (hsupp : ∀ i, i ∉ T → ∀ c, f (i, c) = 0) (s : ι → W)
    (hs : ∀ i ∈ T, HasSum k (fun c => f (i, c)) (s i)) : HasSum k f (∑ i ∈ T, s i) := by
  classical
  intro n
  choose! F hF using fun i (hi : i ∈ T) => hs i hi n
  refine ⟨T.biUnion fun i => (F i).image fun c => (i, c), fun G hG => ?_⟩
  have key : ∀ i ∈ T, ∃ y : W, s i - ∑ p ∈ G with p.1 = i, f p = (X ^ n : k⟦X⟧) • y := by
    intro i hi
    have hsub : F i ⊆ (G.filter fun p => p.1 = i).image Prod.snd := by
      intro c hc
      exact Finset.mem_image.2 ⟨(i, c), Finset.mem_filter.2
        ⟨hG (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨c, hc, rfl⟩⟩), rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := hF i hi _ hsub
    refine ⟨y, ?_⟩
    rw [← hy, Finset.sum_image]
    · congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hp
      rfl
    · intro p hp q hq hpq
      exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) hpq
  have hsplit : ∑ i ∈ T, ∑ p ∈ G with p.1 = i, f p = ∑ p ∈ G, f p := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (hsupp p.1 h p.2).symm
  rw [← hsplit, ← Finset.sum_sub_distrib]
  exact exists_sum_eq_smul k T key

/-- A `0`-convergent family `b` of power series over a commutative `ℚ`-algebra, indexed
by multi-exponents, is zero as soon as, for all integer points `x` above a bound, the family
`κ ↦ b κ * ∏ i, (d i * x i) ^ κ i` has sum `0`; here the `d i` are non-zero integers.  Each
coefficient gives a polynomial vanishing on a box with infinite sides, and so does its image
under every `ℚ`-linear form on the coefficients. -/
theorem eq_zero_of_forall_hasSum_prod_zero {k : Type*} [CommRing k] [Algebra ℚ k] {J : Type*}
    (d : J → ℕ) (hd : ∀ j, d j ≠ 0) (bound : J → ℕ) (b : (J →₀ ℕ) → k⟦X⟧)
    (hb : IsZeroConvergent k b)
    (hsum : ∀ x : J → ℕ, (∀ j, bound j ≤ x j) →
      HasSum k (fun κ => b κ * κ.prod fun i a => ((d i * x i : ℕ) : k⟦X⟧) ^ a) 0) : b = 0 := by
  classical
  funext κ₀
  ext N
  rw [Pi.zero_apply, map_zero]
  -- the finitely many indices whose coefficient of index `N` may be non-zero
  let S : Finset (J →₀ ℕ) := (hb (N + 1)).toFinset
  have hS : ∀ κ, κ ∉ S → coeff N (b κ) = 0 := by
    intro κ hκ
    have h : ∃ y : k⟦X⟧, b κ = (X ^ (N + 1) : k⟦X⟧) • y := by
      by_contra hcon
      exact hκ ((Set.Finite.mem_toFinset _).2 hcon)
    exact exists_eq_X_pow_smul_iff.1 h N (Nat.lt_succ_self N)
  -- the coefficients of index `N` give a relation at every large integer point
  have hrel : ∀ x : J → ℕ, (∀ j, bound j ≤ x j) →
      ∑ κ ∈ S, coeff N (b κ) * κ.prod (fun i a => ((d i * x i : ℕ) : k) ^ a) = 0 := by
    intro x hx
    obtain ⟨F, hF⟩ := hsum x hx (N + 1)
    obtain ⟨z, hz⟩ := hF (F ∪ S) Finset.subset_union_left
    have hterm : ∀ κ : J →₀ ℕ,
        coeff N (b κ * κ.prod fun i a => ((d i * x i : ℕ) : k⟦X⟧) ^ a) =
          coeff N (b κ) * κ.prod fun i a => ((d i * x i : ℕ) : k) ^ a := by
      intro κ
      have hC : (κ.prod fun i a => ((d i * x i : ℕ) : k⟦X⟧) ^ a) =
          C (κ.prod fun i a => ((d i * x i : ℕ) : k) ^ a) := by
        simp only [Finsupp.prod, map_prod, map_pow, map_natCast]
      rw [hC, coeff_mul_C]
    have h0 : coeff N (∑ κ ∈ F ∪ S,
        b κ * κ.prod fun i a => ((d i * x i : ℕ) : k⟦X⟧) ^ a) = 0 := by
      have h1 : (∑ κ ∈ F ∪ S, b κ * κ.prod fun i a => ((d i * x i : ℕ) : k⟦X⟧) ^ a) =
          (X ^ (N + 1) : k⟦X⟧) * (-z) := by
        rw [mul_neg, ← smul_eq_mul, ← hz]
        abel
      rw [h1, coeff_X_pow_mul', if_neg (Nat.not_succ_le_self N)]
    rw [map_sum] at h0
    simp_rw [hterm] at h0
    rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := F) (s₂ := S))] at h0
    · exact h0
    · intro κ _ hκ
      rw [hS κ hκ, zero_mul]
  by_cases hκ₀ : κ₀ ∈ S
  · -- every rational linear form kills the coefficient
    refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_
    let P : MvPolynomial J ℚ := ∑ κ ∈ S, MvPolynomial.monomial κ (φ (coeff N (b κ)))
    have hP : P = 0 := by
      refine MvPolynomial.funext_set
        (fun i => (fun n : ℕ => ((d i * n : ℕ) : ℚ)) '' Set.Ici (bound i)) (fun i => ?_) ?_
      · refine (Set.Ici_infinite (bound i)).image (Function.Injective.injOn ?_)
        exact Nat.cast_injective.comp (mul_right_injective₀ (hd i))
      · intro y hy
        rw [map_zero]
        choose x hx hxy using fun i => hy i (Set.mem_univ i)
        have h1 := congrArg φ (hrel x hx)
        rw [map_zero, map_sum] at h1
        simp only [P, map_sum, MvPolynomial.eval_monomial]
        rw [← h1]
        refine Finset.sum_congr rfl fun κ _ => ?_
        have h2 : (κ.prod fun i a => ((d i * x i : ℕ) : k) ^ a) =
            algebraMap ℚ k (κ.prod fun i a => y i ^ a) := by
          simp only [Finsupp.prod, map_prod, map_pow, ← hxy, map_natCast]
        have h3 : coeff N (b κ) * algebraMap ℚ k (κ.prod fun i a => y i ^ a) =
            (κ.prod fun i a => y i ^ a) • coeff N (b κ) := by
          rw [Algebra.smul_def, mul_comm]
        rw [h2, h3, map_smul, smul_eq_mul, mul_comm]
    have h := congrArg (MvPolynomial.coeff κ₀) hP
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero,
      Finset.sum_ite_eq', if_pos hκ₀] at h
    exact h
  · exact hS κ₀ hκ₀

/-- Uniqueness of coordinates from triangular tests.  Let `e` be a family of elements of a
`k⟦X⟧`-module indexed by triples `(m, n, κ)`, `κ` a multi-exponent, and let `deg n` be a degree
of the middle index.  Suppose that for every pair `(m₀, n₀)` and all large `x` there are a
finite set `T` of pairs of the degree of `n₀` containing `(m₀, n₀)` and linear forms `ℓ j`
such that `ℓ j (e (m, n, κ))` is `(∏ i, (d i * x i) ^ κ i) * c j (m, n)` for `(m, n)` in `T`,
vanishes for the other pairs of degree at least that of `n₀`, and the matrix `c` has trivial
kernel on `T`.  Then the only `0`-convergent family of coefficients whose combination of `e`
has sum `0` is the zero family. -/
theorem eq_zero_of_hasSum_zero_of_tests {k : Type*} [CommRing k] [Algebra ℚ k] {V : Type*}
    [AddCommGroup V] [Module k⟦X⟧ V] {M N J : Type*} [Finite J]
    (e : M × N × (J →₀ ℕ) → V) (deg : N → ℕ) (d : J → ℕ) (hd : ∀ j, d j ≠ 0)
    (htest : ∀ (m₀ : M) (n₀ : N), ∃ bound : J → ℕ, ∀ x : J → ℕ, (∀ j, bound j ≤ x j) →
      ∃ (T : Finset (M × N)) (𝒥 : Type) (ℓ : 𝒥 → V →ₗ[k⟦X⟧] k⟦X⟧) (c : 𝒥 → M × N → k⟦X⟧),
        (m₀, n₀) ∈ T ∧ (∀ τ ∈ T, deg τ.2 = deg n₀) ∧
        (∀ j m n κ, (m, n) ∈ T →
          ℓ j (e (m, n, κ)) = (κ.prod fun i a => ((d i * x i : ℕ) : k⟦X⟧) ^ a) * c j (m, n)) ∧
        (∀ j m n κ, (m, n) ∉ T → deg n₀ ≤ deg n → ℓ j (e (m, n, κ)) = 0) ∧
        ∀ p : M × N → k⟦X⟧, (∀ j, ∑ τ ∈ T, p τ * c j τ = 0) → ∀ τ ∈ T, p τ = 0)
    (a : M × N × (J →₀ ℕ) → k⟦X⟧) (ha : IsZeroConvergent k a)
    (hsum : HasSum k (fun σ => a σ • e σ) 0) : a = 0 := by
  have main : ∀ D : ℕ, ∀ (m : M) (n : N) (κ : J →₀ ℕ), deg n = D → a (m, n, κ) = 0 := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
      intro m₀ n₀ κ₀ hD
      obtain ⟨bound, hbound⟩ := htest m₀ n₀
      have hzc : ∀ τ : M × N, IsZeroConvergent k fun κ => a (τ.1, τ.2, κ) := fun τ =>
        ha.comp_injective k (f := fun κ : J →₀ ℕ => (τ.1, τ.2, κ)) fun κ κ' h => by
          simpa using h
      have hb : (fun κ => a (m₀, n₀, κ)) = 0 := by
        refine eq_zero_of_forall_hasSum_prod_zero d hd bound _ (hzc (m₀, n₀)) fun x hx => ?_
        obtain ⟨T, 𝒥, ℓ, c, hT0, hTdeg, hℓT, hℓ0, hker⟩ := hbound x hx
        -- the sums over the multi-exponents
        have hex : ∀ τ : M × N, ∃ q : k⟦X⟧, HasSum k
            (fun κ => a (τ.1, τ.2, κ) * κ.prod fun i a => ((d i * x i : ℕ) : k⟦X⟧) ^ a) q :=
          fun τ => ((hzc τ).smul_right k fun κ : J →₀ ℕ =>
            κ.prod fun i a => ((d i * x i : ℕ) : k⟦X⟧) ^ a).exists_hasSum k
        choose q hq using hex
        have hzero : ∀ j, ∑ τ ∈ T, q τ * c j τ = 0 := by
          intro j
          have h1 : HasSum k (fun σ => ℓ j (a σ • e σ)) (ℓ j 0) := hsum.map k (ℓ j)
          have h2 : HasSum k
              (fun p : (M × N) × (J →₀ ℕ) => ℓ j (a (p.1.1, p.1.2, p.2) • e (p.1.1, p.1.2, p.2)))
              (∑ τ ∈ T, q τ * c j τ) := by
            refine hasSum_of_forall_hasSum_fst k T _ ?_ _ ?_
            · rintro ⟨m, n⟩ hτ κ
              simp only
              rcases lt_or_ge (deg n) (deg n₀) with hlt | hge
              · rw [ih (deg n) (hD ▸ hlt) m n κ rfl, zero_smul, map_zero]
              · rw [map_smul, hℓ0 j m n κ hτ hge, smul_zero]
            · rintro ⟨m, n⟩ hτ
              have h3 := (hq (m, n)).smul k (c j (m, n))
              convert h3 using 1
              · funext κ
                simp only [map_smul, hℓT j m n κ hτ, Pi.smul_apply, smul_eq_mul]
                ring
              · rw [smul_eq_mul, mul_comm]
          have h4 := h2.comp_equiv k (Equiv.prodAssoc M N (J →₀ ℕ)).symm
          have h5 : HasSum k (fun σ => ℓ j (a σ • e σ)) (∑ τ ∈ T, q τ * c j τ) := h4
          rw [h5.unique k h1, map_zero]
        have hq0 := hker q hzero (m₀, n₀) hT0
        have := hq (m₀, n₀)
        rwa [hq0] at this
      exact congrFun hb κ₀
  funext σ
  obtain ⟨m, n, κ⟩ := σ
  exact main (deg n) m n κ rfl

end Hadic
