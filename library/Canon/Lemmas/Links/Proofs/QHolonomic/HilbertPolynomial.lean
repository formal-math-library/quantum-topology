import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.WellQuasiOrder

/-!
# Hilbert polynomials of cyclic modules over an algebra with a basis of monomials

Let an algebra over a field have a basis of monomials, indexed by the exponents of `n` variables,
such that the product of two monomials is a nonzero multiple of the monomial with the sum of the
exponents. This file proves that for every left ideal the dimension of the space of the elements of
degree at most `m`, modulo the ideal, is a polynomial in `m` for large `m`. The exponents of the
leading monomials of the ideal form an upper set, and the number of exponents of degree at most `m`
in an upper set is a polynomial in `m` for large `m`.
-/

noncomputable section

namespace Published.Links.QWeyl

open Filter Polynomial

/-- The function `h` agrees with a polynomial for all large arguments. -/
def EventuallyPolynomial (h : ℕ → ℚ) : Prop :=
  ∃ P : ℚ[X], ∀ᶠ m : ℕ in atTop, h m = P.eval (m : ℚ)

namespace EventuallyPolynomial

variable {g h : ℕ → ℚ}

theorem add (hg : EventuallyPolynomial g) (hh : EventuallyPolynomial h) :
    EventuallyPolynomial fun m => g m + h m := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := hh
  exact ⟨P + Q, (hP.and hQ).mono fun m hm => by simp [hm.1, hm.2]⟩

theorem sub (hg : EventuallyPolynomial g) (hh : EventuallyPolynomial h) :
    EventuallyPolynomial fun m => g m - h m := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := hh
  exact ⟨P - Q, (hP.and hQ).mono fun m hm => by simp [hm.1, hm.2]⟩

theorem comp_succ (hg : EventuallyPolynomial g) : EventuallyPolynomial fun m => g (m + 1) := by
  obtain ⟨P, hP⟩ := hg
  refine ⟨P.comp (X + 1), ((tendsto_add_atTop_nat 1).eventually hP).mono fun m hm => ?_⟩
  simpa using hm

theorem of_comp_succ (hg : EventuallyPolynomial fun m => g (m + 1)) : EventuallyPolynomial g := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  refine ⟨P.comp (X - 1), eventually_atTop.2 ⟨N + 1, fun m hm => ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using hN k (by omega)

/-- Every polynomial is the difference of the values of another one at consecutive arguments. -/
theorem exists_eval_succ_sub (P : ℚ[X]) :
    ∃ Q : ℚ[X], ∀ x, Q.eval (x + 1) - Q.eval x = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add P P' hP hP' =>
    obtain ⟨Q, hQ⟩ := hP
    obtain ⟨Q', hQ'⟩ := hP'
    exact ⟨Q + Q', fun x => by rw [eval_add, eval_add, eval_add, ← hQ, ← hQ']; ring⟩
  | monomial n a =>
    refine ⟨C (a / (n + 1)) * Polynomial.bernoulli (n + 1), fun x => ?_⟩
    have h := bernoulli_eval_one_add (n + 1) x
    have h0 : a / (n + 1) * ((n : ℚ) + 1) = a := div_mul_cancel₀ a (by positivity)
    simp only [eval_mul, eval_C]
    rw [add_comm x, h, eval_monomial, Nat.add_sub_cancel]
    push_cast
    linear_combination x ^ n * h0

/-- A function whose differences at consecutive arguments agree with a polynomial does so itself. -/
theorem of_succ_sub (hg : EventuallyPolynomial fun m => g (m + 1) - g m) :
    EventuallyPolynomial g := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := exists_eval_succ_sub P
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  refine ⟨Q + C (g N - Q.eval (N : ℚ)), eventually_atTop.2 ⟨N, fun m hm => ?_⟩⟩
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 := hN m hm
    have h2 := hQ m
    rw [eval_add, eval_C] at ih ⊢
    push_cast
    linarith

end EventuallyPolynomial

section Count

/-- An increasing sequence of upper sets in a well-quasi-ordered type does not increase at some
step. -/
theorem exists_succ_eq {α : Type*} [Preorder α] [WellQuasiOrderedLE α] {A : ℕ → Set α}
    (hA : ∀ k, IsUpperSet (A k)) (hmono : Monotone A) : ∃ k, A (k + 1) = A k := by
  by_contra! h
  have h' (k : ℕ) : ∃ x, x ∈ A (k + 1) ∧ x ∉ A k := by
    by_contra! hk
    exact h k (Set.Subset.antisymm hk (hmono k.le_succ))
  choose x hx hx' using h'
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (α := α) x
  exact hx' j (hmono (Nat.succ_le_of_lt hij) (hA _ hle (hx i)))

/-- The number of exponents of degree at most `m` in a set of exponents. -/
def countLE {n : ℕ} (A : Set (Fin n → ℕ)) (m : ℕ) : ℕ := {a ∈ A | ∑ i, a i ≤ m}.ncard

theorem finite_sum_le {n : ℕ} (A : Set (Fin n → ℕ)) (m : ℕ) : {a ∈ A | ∑ i, a i ≤ m}.Finite := by
  refine (Set.finite_Icc 0 fun _ : Fin n => m).subset fun a ha =>
    ⟨fun i => Nat.zero_le _, fun i => ?_⟩
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha.2

/-- The exponents of the last variables for which the exponent with first entry zero lies in `A`. -/
def zeroSlice {n : ℕ} (A : Set (Fin (n + 1) → ℕ)) : Set (Fin n → ℕ) :=
  {a | (Fin.cons 0 a : Fin (n + 1) → ℕ) ∈ A}

/-- The exponents that lie in `A` after their first entry is raised by one. -/
def lowerFirst {n : ℕ} (A : Set (Fin (n + 1) → ℕ)) : Set (Fin (n + 1) → ℕ) :=
  {a | (Fin.cons (a 0 + 1) (Fin.tail a) : Fin (n + 1) → ℕ) ∈ A}

theorem countLE_succ {n : ℕ} (A : Set (Fin (n + 1) → ℕ)) (m : ℕ) :
    countLE A (m + 1) = countLE (zeroSlice A) (m + 1) + countLE (lowerFirst A) m := by
  have h0 : Function.Injective fun a : Fin n → ℕ => (Fin.cons 0 a : Fin (n + 1) → ℕ) :=
    fun a b h => (Fin.cons_injective2 h).2
  have h1 : Function.Injective
      fun a : Fin (n + 1) → ℕ => (Fin.cons (a 0 + 1) (Fin.tail a) : Fin (n + 1) → ℕ) :=
    fun a b h => by
      obtain ⟨h, h'⟩ := Fin.cons_injective2 h
      rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h', Nat.succ_injective h]
  rw [countLE, countLE, countLE, ← Set.ncard_image_of_injective {a ∈ zeroSlice A | _} h0,
    ← Set.ncard_image_of_injective {a ∈ lowerFirst A | _} h1,
    ← Set.ncard_union_eq ?_ ((finite_sum_le _ _).image _) ((finite_sum_le _ _).image _)]
  · congr 1
    ext a
    constructor
    · rintro ⟨ha, hm⟩
      rw [Fin.sum_univ_succ] at hm
      obtain h | ⟨k, h⟩ : a 0 = 0 ∨ ∃ k, a 0 = k + 1 := by
        rcases a 0 with - | k
        exacts [.inl rfl, .inr ⟨k, rfl⟩]
      · have h2 : (Fin.cons 0 (Fin.tail a) : Fin (n + 1) → ℕ) = a := by
          rw [← h, Fin.cons_self_tail]
        exact .inl ⟨Fin.tail a, ⟨h2.symm ▸ ha, (Nat.le_add_left _ _).trans hm⟩, h2⟩
      · have h2 : (Fin.cons (k + 1) (Fin.tail a) : Fin (n + 1) → ℕ) = a := by
          rw [← h, Fin.cons_self_tail]
        refine .inr ⟨Fin.cons k (Fin.tail a), ⟨h2.symm ▸ ha, ?_⟩, h2⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
        omega
    · rintro (⟨b, ⟨hb, hm⟩, rfl⟩ | ⟨b, ⟨hb, hm⟩, rfl⟩)
      · exact ⟨hb, by simpa [Fin.sum_univ_succ] using hm⟩
      · refine ⟨hb, ?_⟩
        rw [Fin.sum_univ_succ] at hm ⊢
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
        omega
  · rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact absurd (congrFun h 0) (by simp)

/-- The number of exponents of degree at most `m` in an upper set is a polynomial in `m` for large
`m`. -/
theorem eventuallyPolynomial_countLE {n : ℕ} {A : Set (Fin n → ℕ)} (hA : IsUpperSet A) :
    EventuallyPolynomial fun m => countLE A m := by
  induction n with
  | zero =>
    refine ⟨C (A.ncard : ℚ), Eventually.of_forall fun m => ?_⟩
    simp [countLE]
  | succ n ih =>
    have hcons {a b : Fin n → ℕ} (h : a ≤ b) {k l : ℕ} (hk : k ≤ l) :
        (Fin.cons k a : Fin (n + 1) → ℕ) ≤ Fin.cons l b := Fin.cons_le_cons.2 ⟨hk, h⟩
    have hlow {B : Set (Fin (n + 1) → ℕ)} (hB : IsUpperSet B) : IsUpperSet (lowerFirst B) :=
      fun a b hab ha => hB (hcons (fun i => hab _) (Nat.succ_le_succ (hab 0))) ha
    have hzero {B : Set (Fin (n + 1) → ℕ)} (hB : IsUpperSet B) : IsUpperSet (zeroSlice B) :=
      fun a b hab ha => hB (hcons hab le_rfl) ha
    have hsub {B : Set (Fin (n + 1) → ℕ)} (hB : IsUpperSet B) : B ⊆ lowerFirst B := fun a ha =>
      hB (by
        conv_lhs => rw [← Fin.cons_self_tail a]
        exact hcons le_rfl (Nat.le_succ _)) ha
    have hiter (k : ℕ) : IsUpperSet (lowerFirst^[k] A) := by
      induction k with
      | zero => exact hA
      | succ k ih => rw [Function.iterate_succ_apply']; exact hlow ih
    obtain ⟨k, hk⟩ := exists_succ_eq hiter (monotone_nat_of_le_succ fun k => by
      rw [Function.iterate_succ_apply']; exact hsub (hiter k))
    rw [Function.iterate_succ_apply'] at hk
    have hstep (j : ℕ) := (ih (hzero (hiter j))).comp_succ
    have hall (j : ℕ) (hj : j ≤ k) :
        EventuallyPolynomial fun m => countLE (lowerFirst^[j] A) m := by
      induction hj using Nat.decreasingInduction with
      | self =>
        refine .of_succ_sub ?_
        convert hstep k using 2 with m
        rw [countLE_succ, hk, Nat.cast_add, add_sub_cancel_right]
      | of_succ j hj ih =>
        refine .of_comp_succ ?_
        convert (hstep j).add ih using 2 with m
        rw [countLE_succ, Nat.cast_add, Function.iterate_succ_apply']
    exact hall 0 k.zero_le

end Count

section Leading

variable {K A I : Type*} [Field K] [LinearOrder I]

/-- The leading exponents of the elements of a subspace, for a basis indexed by a linear order. -/
def leading [AddCommGroup A] [Module K A] (b : Module.Basis I K A) (N : Submodule K A) : Set I :=
  {i | ∃ x ∈ N, b.repr x i ≠ 0 ∧ ∀ j, i < j → b.repr x j = 0}

section Submodule

variable [AddCommGroup A] [Module K A] (b : Module.Basis I K A) (N : Submodule K A)

/-- The classes of the basis vectors that are not leading exponents of a subspace are linearly
independent modulo the subspace. -/
theorem linearIndepOn_compl_leading : LinearIndepOn K (N.mkQ ∘ b) (leading b N)ᶜ := by
  rw [linearIndepOn_iff]
  intro l hl h
  by_contra hl0
  rw [← Finsupp.apply_linearCombination, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hl0
  refine hl (l.support.max'_mem hne) ⟨_, h, ?_, fun j hj => ?_⟩
  · rw [Module.Basis.repr_linearCombination]
    exact Finsupp.mem_support_iff.1 (l.support.max'_mem hne)
  · rw [Module.Basis.repr_linearCombination]
    exact Finsupp.notMem_support_iff.1 fun h => (l.support.le_max' j h).not_gt hj

variable [WellFoundedLT I]

theorem map_mkQ_span_eq {J : Set I} (hJ : IsLowerSet J) :
    (Submodule.span K (b '' J)).map N.mkQ =
      Submodule.span K ((N.mkQ ∘ b) '' (J \ leading b N)) := by
  rw [Submodule.map_span, ← Set.image_comp]
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono (Set.image_mono Set.sdiff_subset))
  rintro _ ⟨i, hi, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i ∈ leading b N
    · obtain ⟨x, hx, hxi, hxj⟩ := h
      have h0 : N.mkQ (Finsupp.linearCombination K b (b.repr x)) = 0 := by
        rwa [b.linearCombination_repr, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum,
        ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.2 hxi)] at h0
      rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hxi, eq_neg_of_add_eq_zero_left h0]
      refine neg_mem (sum_mem fun j hj => Submodule.smul_mem _ _ ?_)
      rw [Finset.mem_erase, Finsupp.mem_support_iff] at hj
      have hji : j < i := lt_of_le_of_ne (not_lt.1 fun h => hj.2 (hxj j h)) hj.1
      exact ih j hji (hJ hji.le hi)
    · exact Submodule.subset_span ⟨i, ⟨hi, h⟩, rfl⟩

/-- The dimension of the span of the basis vectors in a lower set of indices, modulo a subspace, is
the number of indices in this set that are no leading exponents of the subspace. -/
theorem finrank_map_mkQ_span {J : Set I} (hJ : IsLowerSet J) (hfin : J.Finite) :
    Module.finrank K ((Submodule.span K (b '' J)).map N.mkQ) = (J \ leading b N).ncard := by
  have := (hfin.sdiff (t := leading b N)).fintype
  have h := (linearIndepOn_compl_leading b N).mono (fun _ h => h.2 : J \ leading b N ⊆ _)
  rw [map_mkQ_span_eq b N hJ, Set.image_eq_range, finrank_span_eq_card h.linearIndependent,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

end Submodule

section Algebra

variable [Ring A] [Algebra K A] [AddCommMonoid I] [IsOrderedCancelAddMonoid I]
  {b : Module.Basis I K A}

/-- The leading exponents of a left ideal stay leading exponents when any exponent is added. -/
theorem add_mem_leading (hb : ∀ i j, ∃ c : K, c ≠ 0 ∧ b i * b j = c • b (i + j)) (N : Ideal A)
    {i : I} (hi : i ∈ leading b (N.restrictScalars K)) (k : I) :
    k + i ∈ leading b (N.restrictScalars K) := by
  obtain ⟨x, hx, hxi, hxj⟩ := hi
  choose c hc hmul using hb
  have key (j : I) : b.repr (b k * x) (k + j) = c k j * b.repr x j := by
    have h : (Finsupp.lapply (k + j) ∘ₗ b.repr.toLinearMap ∘ₗ LinearMap.mulLeft K (b k)) =
        c k j • Finsupp.lapply j ∘ₗ b.repr.toLinearMap := b.ext fun l => by
      by_cases hl : l = j
      · subst hl; simp [hmul]
      · simp [hmul, hl]
    exact LinearMap.congr_fun h x
  refine ⟨b k * x, N.mul_mem_left _ hx, by rw [key]; exact mul_ne_zero (hc _ _) hxi, fun j hj => ?_⟩
  by_cases h : ∃ l, j = k + l
  · obtain ⟨l, rfl⟩ := h
    rw [key, hxj l (lt_of_add_lt_add_left hj), mul_zero]
  · push Not at h
    have h : (Finsupp.lapply j ∘ₗ b.repr.toLinearMap ∘ₗ LinearMap.mulLeft K (b k)) = 0 :=
      b.ext fun l => by simp [hmul, (h l).symm]
    exact LinearMap.congr_fun h x

end Algebra

end Leading

/-- **Hilbert polynomials.** Let an algebra over a field have a basis indexed by the exponents of
`n` variables such that the product of two basis vectors is a nonzero multiple of the basis vector
with the sum of the exponents. For every left ideal, the dimension of the span of the basis vectors
of degree at most `m` modulo the ideal is a polynomial in `m` for large `m`. -/
theorem eventuallyPolynomial_finrank {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (b : Module.Basis (Fin n → ℕ) K A) (hb : ∀ i j, ∃ c : K, c ≠ 0 ∧ b i * b j = c • b (i + j))
    (N : Ideal A) : EventuallyPolynomial fun m => Module.finrank K
      ((Submodule.span K (b '' {a | ∑ i, a i ≤ m})).map (N.restrictScalars K).mkQ) := by
  let e : (Fin n → ℕ) ≃ DegLex (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.symm.trans toDegLex
  have he (i j) : e.symm (i + j) = e.symm i + e.symm j := rfl
  have hb' : ∀ i j, ∃ c : K, c ≠ 0 ∧ b.reindex e i * b.reindex e j = c • b.reindex e (i + j) :=
    fun i j => by simpa [he] using hb (e.symm i) (e.symm j)
  let L : Set (Fin n → ℕ) := e ⁻¹' leading (b.reindex e) (N.restrictScalars K)
  have hL : IsUpperSet L := fun a a' h ha => by
    have h' := add_mem_leading hb' N ha (e (a' - a))
    have h'' : a' - a + a = a' := funext fun i => Nat.sub_add_cancel (h i)
    rwa [show e (a' - a) + e a = e a' from e.symm.injective (by simpa [he] using h'')] at h'
  have huniv : IsUpperSet (Set.univ : Set (Fin n → ℕ)) := isUpperSet_univ
  convert (eventuallyPolynomial_countLE huniv).sub (eventuallyPolynomial_countLE hL) using 2 with m
  have hdeg (a : Fin n → ℕ) : (ofDegLex (e a)).degree = ∑ i, a i := by
    rw [Finsupp.degree_eq_sum]
    rfl
  have hJ : IsLowerSet (e '' {a | ∑ i, a i ≤ m}) := by
    rintro x y hxy ⟨a, ha, rfl⟩
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have h := Finsupp.DegLex.monotone_degree hxy
    rw [← e.apply_symm_apply y] at h
    simp only [hdeg] at h
    exact h.trans ha
  have hfin : {a : Fin n → ℕ | ∑ i, a i ≤ m}.Finite := by simpa using finite_sum_le Set.univ m
  have h := finrank_map_mkQ_span (b.reindex e) (N.restrictScalars K) hJ (hfin.image e)
  rw [← Set.image_comp, show b.reindex e ∘ e = b by ext; simp] at h
  have hdiff : e '' {a | ∑ i, a i ≤ m} \ leading (b.reindex e) (N.restrictScalars K) =
      e '' ({a | ∑ i, a i ≤ m} \ L) := by
    rw [Set.image_sdiff e.injective, Set.image_preimage_eq _ e.surjective]
  rw [h, hdiff, Set.ncard_image_of_injective _ e.injective, eq_sub_iff_add_eq, countLE, countLE]
  norm_cast
  have hsub : {a ∈ L | ∑ i, a i ≤ m} ⊆ {a ∈ Set.univ | ∑ i, a i ≤ m} := fun a ha => ⟨trivial, ha.2⟩
  rw [← Set.ncard_sdiff_add_ncard_of_subset hsub (finite_sum_le _ m)]
  congr 2
  ext a
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  tauto

end Published.Links.QWeyl
