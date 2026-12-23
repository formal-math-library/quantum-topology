/-
The exponential of an infinite sum of commuting elements of a complete algebra.
-/
import Canon.Lemmas.Hadic.Exp
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The exponential of an infinite sum

Let `Z` be a multiplicative family of elements of a complete algebra over `k⟦X⟧`, indexed by the
multi-indices `α : ℕ →₀ ℕ`: `Z 0 = 1` and `Z (α + β) = Z α * Z β`, so that `Z α` is the product of
the powers `zₙ ^ αₙ` of the commuting elements `zₙ = Z (single n 1)`.  When `zₙ` is a multiple of
`h ^ (n + 1)`, the exponential of `∑ zₙ` is the sum of the `Z α / α!`.

* `Hadic.sum_pow_eq_sum_finsuppAntidiag`: the multinomial theorem for such a family.
* `Hadic.invFactorial k α`: the scalar `1 / α! = ∏ 1 / αₙ!` of `k⟦X⟧`.
* `Hadic.hasSum_exp_of_mul`: the expansion of the exponential.
-/

open PowerSeries

namespace Hadic

/-- The multinomial theorem for a multiplicative family `Z` indexed by multi-indices. -/
theorem sum_pow_eq_sum_finsuppAntidiag {A ι : Type*} [Ring A] [DecidableEq ι]
    {Z : (ι →₀ ℕ) → A} (h0 : Z 0 = 1) (hadd : ∀ α β, Z (α + β) = Z α * Z β) (s : Finset ι)
    (m : ℕ) :
    (∑ i ∈ s, Z (Finsupp.single i 1)) ^ m =
      ∑ α ∈ s.finsuppAntidiag m, Nat.multinomial s α • Z α := by
  let F : Multiplicative (ι →₀ ℕ) →* A :=
    { toFun := fun α => Z α.toAdd
      map_one' := h0
      map_mul' := fun α β => hadd _ _ }
  let Φ : MvPolynomial ι ℤ →ₐ[ℤ] A := AddMonoidAlgebra.lift ℤ A (ι →₀ ℕ) F
  have hΦ : ∀ α : ι →₀ ℕ, Φ (MvPolynomial.monomial α 1) = Z α := fun α =>
    (AddMonoidAlgebra.lift_single F α 1).trans (one_smul ℤ (Z α))
  have hX : ∀ i : ι, Φ (MvPolynomial.X i) = Z (Finsupp.single i 1) := fun i => hΦ _
  have hprod : ∀ α ∈ s.finsuppAntidiag m,
      Φ (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι ℤ) ^ α i) = Z α := fun α hα => by
    rw [← hΦ α, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.mem_finsuppAntidiag.1 hα).2 _
        fun i _ => pow_zero _]
  have key := congrArg Φ
    (Finset.sum_pow_eq_sum_piAntidiag s (fun i => (MvPolynomial.X i : MvPolynomial ι ℤ)) m)
  rw [map_pow, map_sum, map_sum] at key
  simp only [hX] at key
  rw [key]
  refine (Finset.sum_nbij (fun α : ι →₀ ℕ => (α : ι → ℕ)) (fun α hα => ?_)
    (fun α _ β _ h => DFunLike.coe_injective h) (fun p hp => ?_) fun α hα => ?_).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_finsuppAntidiag.1 hα
    exact Finset.mem_piAntidiag.2 ⟨h1, fun i hi => h2 (Finsupp.mem_support_iff.2 hi)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_piAntidiag.1 (Finset.mem_coe.1 hp)
    refine ⟨Finsupp.onFinset s p h2, Finset.mem_coe.2 (Finset.mem_finsuppAntidiag.2 ⟨h1, ?_⟩), rfl⟩
    exact Finsupp.support_onFinset_subset
  · rw [map_mul, hprod α hα, map_natCast, nsmul_eq_mul]

/-- A multi-index `α` whose weight `∑ αₙ (n + 1)` is less than `M` is supported in `range M` and
has size `∑ αₙ` less than `M`. -/
theorem mem_biUnion_finsuppAntidiag_of_weight_lt {M : ℕ} {α : ℕ →₀ ℕ}
    (h : Finsupp.weight (fun n : ℕ => n + 1) α < M) :
    α ∈ (Finset.range M).biUnion fun m => (Finset.range M).finsuppAntidiag m := by
  have hs : α.support ⊆ Finset.range M := fun n hn => by
    have h1 : n + 1 ≤ Finsupp.weight (fun n : ℕ => n + 1) α :=
      Finsupp.le_weight_of_ne_zero' _ (Finsupp.mem_support_iff.1 hn)
    exact Finset.mem_range.2 (by omega)
  refine Finset.mem_biUnion.2 ⟨(Finset.range M).sum α, Finset.mem_range.2 (lt_of_le_of_lt ?_ h),
    Finset.mem_finsuppAntidiag.2 ⟨rfl, hs⟩⟩
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset α hs (fun n a => a • (n + 1))
    fun n _ => zero_smul ℕ (n + 1)]
  exact Finset.sum_le_sum fun n _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos n)

/-- Finitely many multi-indices `α` have a weight `∑ αₙ (n + 1)` below a given bound. -/
theorem finite_weight_lt (M : ℕ) :
    {α : ℕ →₀ ℕ | Finsupp.weight (fun n : ℕ => n + 1) α < M}.Finite :=
  (Finset.finite_toSet _).subset fun _ h => mem_biUnion_finsuppAntidiag_of_weight_lt h

section Expansion

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {Z : (ℕ →₀ ℕ) → A}

/-- Let `Z` be a multiplicative family for which `Z (single n 1)` is a multiple of `h ^ (n + 1)`.
Then `Z α` is a multiple of `h` to the power `∑ αₙ (n + 1)`. -/
theorem exists_eq_X_pow_weight_smul (h0 : Z 0 = 1) (hadd : ∀ α β, Z (α + β) = Z α * Z β)
    (hZ : ∀ n, ∃ y : A, Z (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y) (α : ℕ →₀ ℕ) :
    ∃ y : A, Z α = (X ^ Finsupp.weight (fun n : ℕ => n + 1) α : k⟦X⟧) • y := by
  have hmul : ∀ {a b : A} {m n : ℕ}, (∃ y : A, a = (X ^ m : k⟦X⟧) • y) →
      (∃ y : A, b = (X ^ n : k⟦X⟧) • y) → ∃ y : A, a * b = (X ^ (m + n) : k⟦X⟧) • y := by
    rintro _ _ m n ⟨y, rfl⟩ ⟨y', rfl⟩
    exact ⟨y * y', by rw [smul_mul_smul_comm, pow_add]⟩
  have hzero : ∃ y : A, Z 0 = (X ^ 0 : k⟦X⟧) • y := ⟨1, by rw [h0, pow_zero, one_smul]⟩
  induction α using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact hzero
  | add α β hα hβ =>
    rw [hadd, map_add]
    exact hmul hα hβ
  | single n a =>
    induction a with
    | zero =>
      rw [Finsupp.single_zero, map_zero]
      exact hzero
    | succ a ih =>
      rw [Finsupp.single_add, hadd, map_add, Finsupp.weight_single _ n 1, one_smul]
      exact hmul ih (hZ n)

/-- Such a family tends to `0`. -/
theorem isZeroConvergent_of_mul (h0 : Z 0 = 1) (hadd : ∀ α β, Z (α + β) = Z α * Z β)
    (hZ : ∀ n, ∃ y : A, Z (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y) :
    IsZeroConvergent k Z := by
  refine fun M => (finite_weight_lt M).subset fun α hα => ?_
  by_contra h
  obtain ⟨y, hy⟩ := exists_eq_X_pow_weight_smul k h0 hadd hZ α
  refine hα ⟨(X ^ (Finsupp.weight (fun n : ℕ => n + 1) α - M) : k⟦X⟧) • y, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (not_lt.1 h), hy]

variable [Algebra ℚ k]

/-- The scalar `1 / α! = ∏ 1 / αₙ!` of `k⟦X⟧`, for a multi-index `α`. -/
noncomputable def invFactorial {ι : Type*} (α : ι →₀ ℕ) : k⟦X⟧ :=
  C (algebraMap ℚ k (α.prod fun _ a => (a.factorial : ℚ)⁻¹))

/-- The multinomial theorem, divided by the factorial: for a multiplicative family `Z`, the
element `(∑ zₙ) ^ m / m!` is the sum of the `Z α / α!` over the multi-indices of size `m`. -/
theorem smul_sum_pow_eq_sum (h0 : Z 0 = 1) (hadd : ∀ α β, Z (α + β) = Z α * Z β) (s : Finset ℕ)
    (m : ℕ) :
    (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) •
        (∑ i ∈ s, Z (Finsupp.single i 1)) ^ m =
      ∑ α ∈ s.finsuppAntidiag m, invFactorial k α • Z α := by
  rw [sum_pow_eq_sum_finsuppAntidiag h0 hadd, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_finsuppAntidiag.1 hα
  have h3 : (m.factorial : ℚ)⁻¹ * (Nat.multinomial s α : ℚ) =
      α.prod fun _ a => (a.factorial : ℚ)⁻¹ := by
    have h4 := Nat.multinomial_spec s α
    have h5 : s.sum (fun i => α i) = m := h1
    rw [h5] at h4
    have h6 : (∏ i ∈ s, ((α i).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [Finsupp.prod_of_support_subset α h2 _ fun i _ => by simp, Finset.prod_inv_distrib,
      ← h4, Nat.cast_mul, Nat.cast_prod, mul_inv, mul_assoc, inv_mul_cancel₀, mul_one]
    exact Nat.cast_ne_zero.2 (Nat.multinomial_pos s α).ne'
  rw [invFactorial, ← h3, map_mul, map_mul, mul_smul, map_natCast, map_natCast, Nat.cast_smul_eq_nsmul]

omit [Algebra ℚ k] in
/-- When `Z (single n 1)` is a multiple of `h ^ (n + 1)`, the sum of these elements is, up to a
multiple of `h ^ M`, the sum of the first `M` of them. -/
theorem exists_sub_sum_range_eq_smul
    (hZ : ∀ n, ∃ y : A, Z (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y) {s : A}
    (hs : HasSum k (fun n : ℕ => Z (Finsupp.single n 1)) s) (M : ℕ) :
    ∃ y : A, s - ∑ n ∈ Finset.range M, Z (Finsupp.single n 1) = (X ^ M : k⟦X⟧) • y := by
  obtain ⟨F, hF⟩ := hs M
  obtain ⟨y, hy⟩ := hF (F ∪ Finset.range M) Finset.subset_union_left
  obtain ⟨y', hy'⟩ := exists_sum_eq_smul k (n := M) ((F ∪ Finset.range M) \ Finset.range M)
    (x := fun n => Z (Finsupp.single n 1)) fun n hn =>
      exists_eq_smul_of_le k (Nat.le_succ_of_le (not_lt.1 fun h =>
        (Finset.mem_sdiff.1 hn).2 (Finset.mem_range.2 h))) (hZ n)
  refine ⟨y + y', ?_⟩
  rw [smul_add, ← hy, ← hy', ← Finset.sum_sdiff (Finset.subset_union_right (s₁ := F))]
  abel

/-- **The exponential of an infinite sum.**  Let `Z` be a multiplicative family in a complete
algebra for which `zₙ = Z (single n 1)` is a multiple of `h ^ (n + 1)`.  The exponential of the
sum of the `zₙ` is the sum of the `Z α / α!` over all multi-indices `α`. -/
theorem hasSum_exp_of_mul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (h0 : Z 0 = 1)
    (hadd : ∀ α β, Z (α + β) = Z α * Z β)
    (hZ : ∀ n, ∃ y : A, Z (Finsupp.single n 1) = (X ^ (n + 1) : k⟦X⟧) • y) {s : A}
    (hs : HasSum k (fun n : ℕ => Z (Finsupp.single n 1)) s) :
    HasSum k (fun α => invFactorial k α • Z α) (exp k s) := by
  have hsX : ∃ y : A, s = (X : k⟦X⟧) • y := by
    obtain ⟨y, hy⟩ := exists_sub_sum_range_eq_smul k hZ hs 1
    obtain ⟨y', hy'⟩ := hZ 0
    rw [Finset.sum_range_one, hy', zero_add, pow_one, sub_eq_iff_eq_add, ← smul_add] at hy
    exact ⟨_, hy⟩
  intro M
  obtain ⟨y, hy⟩ := exists_sub_sum_range_eq_smul k hZ hs M
  have hmk : Ideal.Quotient.mk (powIdeal k A M) s = Ideal.Quotient.mk (powIdeal k A M)
      (∑ n ∈ Finset.range M, Z (Finsupp.single n 1)) :=
    Ideal.Quotient.eq.2 ((mem_powIdeal k A).2 ⟨y, hy.symm⟩)
  have key : Ideal.Quotient.mk (powIdeal k A M) (exp k s) =
      Ideal.Quotient.mk (powIdeal k A M)
        (∑ α ∈ (Finset.range M).biUnion fun m => (Finset.range M).finsuppAntidiag m,
          invFactorial k α • Z α) := by
    have hdisj : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun m => (Finset.range M).finsuppAntidiag m := fun m _ m' _ hmm' =>
      Finset.disjoint_left.2 fun α hα hα' => hmm' ((Finset.mem_finsuppAntidiag.1 hα).1.symm.trans
        (Finset.mem_finsuppAntidiag.1 hα').1)
    rw [exp, mk_tsum_smul_pow k _ hsX M, hmk, Finset.sum_biUnion hdisj]
    refine (Finset.sum_congr rfl fun m _ => ?_).trans (map_sum _ _ _).symm
    rw [← smul_sum_pow_eq_sum k h0 hadd, ← map_pow]
    exact (map_smul (Ideal.Quotient.mkₐ k⟦X⟧ (powIdeal k A M)) _ _).symm
  refine ⟨(Finset.range M).biUnion fun m => (Finset.range M).finsuppAntidiag m, fun G hG => ?_⟩
  obtain ⟨w, hw⟩ := (mem_powIdeal k A).1 (Ideal.Quotient.eq.1 key)
  obtain ⟨w', hw'⟩ := exists_sum_eq_smul k (n := M)
    (G \ (Finset.range M).biUnion fun m => (Finset.range M).finsuppAntidiag m)
    (x := fun α => invFactorial k α • Z α) fun α hα => by
      obtain ⟨v, hv⟩ := exists_eq_smul_of_le k (not_lt.1 fun h =>
        (Finset.mem_sdiff.1 hα).2 (mem_biUnion_finsuppAntidiag_of_weight_lt h))
        (exists_eq_X_pow_weight_smul k h0 hadd hZ α)
      exact ⟨invFactorial k α • v, by rw [hv, smul_comm]⟩
  refine ⟨w - w', ?_⟩
  rw [smul_sub, hw, ← hw', ← Finset.sum_sdiff hG]
  abel

end Expansion

end Hadic
