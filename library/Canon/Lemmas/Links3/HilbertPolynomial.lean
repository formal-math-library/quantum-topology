import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.PWO
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Order.WellFoundedSet

/-!
# Hilbert polynomials of spans of monomials

Let a vector `v u` of a vector space be given for every tuple `u` of natural numbers, and suppose
that for every tuple `d` some linear map takes each `v u` to a nonzero multiple of `v (u + d)`. Then
the dimension of the span of the vectors `v u` with `∑ u ≤ m` is a polynomial in `m` for large `m`.

The tuples `u` for which `v u` depends on the vectors of smaller tuples form an upward closed set,
in the order by sum and then lexicographically, and the dimension counts the tuples outside this
set.

## Main definition

* `Published3.Links.IsEventuallyPolynomial`: sequences that agree with a polynomial from some index
  on.

## Main results

* `Published3.Links.isEventuallyPolynomial_numOutside`: the tuples outside an upward closed set.
* `Published3.Links.isEventuallyPolynomial_finrank_span`: the dimensions.
-/

open Filter Polynomial Finset

namespace Published3.Links

/-- A sequence of rational numbers is eventually polynomial when a polynomial has all but finitely
many of its terms as values. -/
def IsEventuallyPolynomial (f : ℕ → ℚ) : Prop := ∃ P : ℚ[X], ∀ᶠ m : ℕ in atTop, f m = P.eval (m : ℚ)

namespace IsEventuallyPolynomial

/-- The sums of the first values of a polynomial are the values of a polynomial. -/
theorem exists_sum_eval_eq (P : ℚ[X]) :
    ∃ Q : ℚ[X], ∀ n : ℕ, ∑ k ∈ range n, P.eval (k : ℚ) = Q.eval (n : ℚ) := by
  induction P using Polynomial.induction_on' with
  | add P P' h h' =>
    obtain ⟨Q, hQ⟩ := h
    obtain ⟨Q', hQ'⟩ := h'
    exact ⟨Q + Q', fun n => by simp only [eval_add, sum_add_distrib, hQ, hQ']⟩
  | monomial p a =>
    refine ⟨C a * ∑ i ∈ range (p + 1), C (bernoulli i * ((p + 1).choose i) / (p + 1)) *
      X ^ (p + 1 - i), fun n => ?_⟩
    simp only [eval_monomial, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X]
    rw [← mul_sum, sum_range_pow]
    congr 1
    exact sum_congr rfl fun i _ => by ring

variable {f g : ℕ → ℚ}

/-- Constant sequences are eventually polynomial. -/
theorem const (c : ℚ) : IsEventuallyPolynomial fun _ => c := ⟨C c, .of_forall fun _ => eval_C.symm⟩

/-- Sums of two eventually polynomial sequences are eventually polynomial. -/
theorem add (hf : IsEventuallyPolynomial f) (hg : IsEventuallyPolynomial g) :
    IsEventuallyPolynomial fun m => f m + g m := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, by filter_upwards [hP, hQ] with m h h'; rw [h, h', eval_add]⟩

/-- Finite sums of eventually polynomial sequences are eventually polynomial. -/
theorem sum {α : Type*} (s : Finset α) {f : α → ℕ → ℚ}
    (hf : ∀ a ∈ s, IsEventuallyPolynomial (f a)) :
    IsEventuallyPolynomial fun m => ∑ a ∈ s, f a m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb => hf b (mem_insert_of_mem hb))

/-- Shifts of eventually polynomial sequences are eventually polynomial. -/
theorem comp_sub (hf : IsEventuallyPolynomial f) (k : ℕ) :
    IsEventuallyPolynomial fun m => f (m - k) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨P.comp (X - C (k : ℚ)), ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat k).eventually hP, eventually_ge_atTop k] with m h h'
  rw [h, eval_comp, Nat.cast_sub h']
  simp

/-- The partial sums of an eventually polynomial sequence are eventually polynomial. -/
theorem sum_range (hf : IsEventuallyPolynomial f) :
    IsEventuallyPolynomial fun m => ∑ j ∈ range (m + 1), f j := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  obtain ⟨Q, hQ⟩ := exists_sum_eval_eq P
  refine ⟨Q.comp (X + C 1) + C (∑ j ∈ range N, (f j - P.eval (j : ℚ))), ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  have h : ∑ j ∈ range (m + 1), (f j - P.eval (j : ℚ)) =
      ∑ j ∈ range N, (f j - P.eval (j : ℚ)) := by
    refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_).symm
    rw [hN j (by simpa using hj), sub_self]
  rw [sum_sub_distrib, sub_eq_iff_eq_add] at h
  rw [h, hQ]
  simp only [eval_add, eval_comp, eval_X, eval_C, Nat.cast_add, Nat.cast_one]
  ring

end IsEventuallyPolynomial

/-! ### Tuples outside an upward closed set -/

/-- An increasing sequence of upward closed sets of tuples of natural numbers is constant from some
index on. -/
theorem exists_forall_ge_eq {N : ℕ} {S : ℕ → Set (Fin N → ℕ)} (hS : ∀ k, IsUpperSet (S k))
    (hmono : Monotone S) : ∃ k₀, ∀ k ≥ k₀, S k = S k₀ := by
  by_contra! h
  have h' : ∀ k₀, ∃ k, k₀ ≤ k ∧ ∃ u ∈ S k, u ∉ S k₀ := fun k₀ => by
    obtain ⟨k, hk, hne⟩ := h k₀
    exact ⟨k, hk, Set.not_subset.1 fun hsub => hne (hsub.antisymm (hmono hk))⟩
  choose n hn u hu hu' using h'
  let κ : ℕ → ℕ := fun i => n^[i] 0
  have hκ : Monotone κ := monotone_nat_of_le_succ fun i => by
    simp only [κ, Function.iterate_succ_apply']
    exact hn _
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (α := Fin N → ℕ) fun i => u (κ i)
  refine hu' (κ j) (hS _ hle (hmono (hκ (Nat.succ_le_of_lt hij)) ?_))
  simp only [κ, Function.iterate_succ_apply']
  exact hu _

/-- There are finitely many tuples of natural numbers with bounded sum. -/
instance finite_sum_le {σ : Type*} [Fintype σ] (S : Set (σ → ℕ)) (m : ℕ) :
    Finite {u : σ → ℕ // u ∉ S ∧ ∑ i, u i ≤ m} :=
  Finite.of_injective (β := σ → Fin (m + 1))
    (fun u i => ⟨u.1 i, Nat.lt_succ_of_le ((single_le_sum (f := u.1) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans u.2.2)⟩)
    fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

/-- The number of tuples with sum at most `m` that lie outside a set. -/
noncomputable def numOutside {σ : Type*} [Fintype σ] (S : Set (σ → ℕ)) (m : ℕ) : ℕ :=
  Nat.card {u : σ → ℕ // u ∉ S ∧ ∑ i, u i ≤ m}

/-- The tuples are counted by their first entry. -/
theorem numOutside_succ {N : ℕ} (S : Set (Fin (N + 1) → ℕ)) (m : ℕ) :
    numOutside S m =
      ∑ k ∈ range (m + 1), numOutside {u : Fin N → ℕ | Fin.cons k u ∈ S} (m - k) := by
  let e : {u : Fin (N + 1) → ℕ // u ∉ S ∧ ∑ i, u i ≤ m} ≃
      Σ k : Fin (m + 1), {u : Fin N → ℕ // u ∉ {u | Fin.cons (k : ℕ) u ∈ S} ∧ ∑ i, u i ≤ m - k} :=
    { toFun := fun u => ⟨⟨u.1 0, by have := u.2.2; rw [Fin.sum_univ_succ] at this; omega⟩,
        ⟨Fin.tail u.1, by rw [Set.mem_ofPred_eq, Fin.cons_self_tail]; exact u.2.1, by
          have := u.2.2; rw [Fin.sum_univ_succ] at this; simp only [Fin.tail]; omega⟩⟩
      invFun := fun p => ⟨Fin.cons (p.1 : ℕ) p.2.1, p.2.2.1, by
        have := p.2.2.2
        have := p.1.2
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega⟩
      left_inv := fun u => Subtype.ext (Fin.cons_self_tail u.1)
      right_inv := fun _ => rfl }
  rw [numOutside, Nat.card_congr e, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range
    (fun k => numOutside {u : Fin N → ℕ | Fin.cons k u ∈ S} (m - k))]
  rfl

/-- **Hilbert polynomial of a monomial ideal.** The number of tuples of natural numbers with sum at
most `m` outside an upward closed set is a polynomial in `m` for large `m`. -/
theorem isEventuallyPolynomial_numOutside {N : ℕ} {S : Set (Fin N → ℕ)} (hS : IsUpperSet S) :
    IsEventuallyPolynomial fun m => (numOutside S m : ℚ) := by
  induction N with
  | zero =>
    have : ∀ m, numOutside S m = numOutside S 0 := fun m => by simp [numOutside]
    simp only [this]
    exact .const _
  | succ N ih =>
    have hup : ∀ k : ℕ, IsUpperSet {u : Fin N → ℕ | Fin.cons k u ∈ S} := fun k u v huv hu =>
      hS (Fin.cons_le_cons.2 ⟨le_rfl, huv⟩) hu
    obtain ⟨k₀, hk₀⟩ := exists_forall_ge_eq hup fun k l hkl u hu =>
      hS (Fin.cons_le_cons.2 ⟨hkl, le_rfl⟩) hu
    have h1 : IsEventuallyPolynomial fun m => ∑ k ∈ range k₀,
        (numOutside {u : Fin N → ℕ | Fin.cons k u ∈ S} (m - k) : ℚ) :=
      .sum _ fun k _ => (ih (hup k)).comp_sub k
    obtain ⟨P, hP⟩ := h1.add ((ih (hup k₀)).sum_range.comp_sub k₀)
    refine ⟨P, ?_⟩
    filter_upwards [hP, eventually_ge_atTop k₀] with m hm hmk
    rw [← hm, numOutside_succ, Nat.cast_sum, ← sum_range_add_sum_Ico _ (by omega : k₀ ≤ m + 1)]
    congr 1
    rw [sum_Ico_eq_sum_range, ← sum_flip, show m + 1 - k₀ = m - k₀ + 1 by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [hk₀ (k₀ + i) (Nat.le_add_right _ _), Nat.sub_add_eq]

/-! ### Spans of families of vectors -/

section Span

open Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The dimension of the span of an initial part of a well-ordered family of vectors is the number
of its members that do not depend on the members before them. -/
theorem finrank_span_image_eq_card {I J : Type*} [LinearOrder J] [WellFoundedLT J] (v : I → V)
    {key : I → J} (hkey : Function.Injective key) (B : Finset I)
    (hB : ∀ u ∈ B, ∀ w, key w < key u → w ∈ B) :
    Module.finrank K (span K (v '' B)) =
      Nat.card {u // u ∉ {u | v u ∈ span K (v '' {w | key w < key u})} ∧ u ∈ B} := by
  classical
  set S : Set I := {u | v u ∈ span K (v '' {w | key w < key u})} with hS
  have hli : ∀ T : Finset I, (∀ u ∈ T, u ∉ S) → LinearIndepOn K v (T : Set I) := by
    intro T
    induction T using Finset.induction_on_max_value key with
    | empty => simp
    | insert a s ha hmax ih =>
      intro hT
      rw [coe_insert]
      refine (ih fun u hu => hT u (mem_insert_of_mem hu)).insert fun hmem =>
        hT a (mem_insert_self a s) (span_mono (Set.image_mono fun u hu => ?_) hmem)
      exact lt_of_le_of_ne (hmax u hu) fun h => ha (hkey h ▸ hu)
  have hspan : span K (v '' B) = span K (v '' (B.filter (· ∉ S) : Finset I)) := by
    refine le_antisymm (span_le.2 ?_) (span_mono (Set.image_mono (filter_subset _ _)))
    rintro _ ⟨u, hu, rfl⟩
    induction h : key u using WellFoundedLT.induction generalizing u with
    | ind j ih =>
      subst h
      by_cases hu' : u ∈ S
      · refine span_le.2 ?_ hu'
        rintro _ ⟨w, hw, rfl⟩
        exact ih _ hw w (hB u hu w hw) rfl
      · exact subset_span ⟨u, by simp [hu', mem_coe.1 hu], rfl⟩
  rw [hspan, Set.image_eq_range]
  refine (finrank_span_eq_card (hli (B.filter (· ∉ S)) fun u hu => (mem_filter.1 hu).2)).trans ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by simp [and_comm])

/-- **Hilbert polynomial.** Let vectors `v u` be given for the tuples `u` of natural numbers, and
for every tuple `d` a linear map that takes each `v u` to a nonzero multiple of `v (u + d)`. Then
the dimension of the span of the vectors `v u` with `∑ u ≤ m` is a polynomial in `m` for large `m`.
-/
theorem isEventuallyPolynomial_finrank_span {σ : Type*} [Fintype σ] (v : (σ → ℕ) → V)
    (T : (σ → ℕ) → V →ₗ[K] V) (hT : ∀ d u, ∃ c : K, c ≠ 0 ∧ T d (v u) = c • v (u + d)) :
    IsEventuallyPolynomial fun m =>
      (Module.finrank K (span K (v '' {u | ∑ i, u i ≤ m})) : ℚ) := by
  suffices H : ∀ (N : ℕ) (v : (Fin N → ℕ) → V) (T : (Fin N → ℕ) → V →ₗ[K] V),
      (∀ d u, ∃ c : K, c ≠ 0 ∧ T d (v u) = c • v (u + d)) → IsEventuallyPolynomial fun m =>
        (Module.finrank K (span K (v '' {u | ∑ i, u i ≤ m})) : ℚ) by
    let e := Fintype.equivFin σ
    have h := H _ (fun u => v (u ∘ e)) (fun d => T (d ∘ e)) fun d u => hT (d ∘ e) (u ∘ e)
    have hset : ∀ m, v '' {u | ∑ i, u i ≤ m} =
        (fun u : Fin (Fintype.card σ) → ℕ => v (u ∘ e)) '' {u | ∑ i, u i ≤ m} := fun m => by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u ∘ e.symm, ?_, by simp [Function.comp_assoc]⟩
        rw [Set.mem_ofPred_eq, ← e.sum_comp]
        simpa using hu
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u ∘ e, ?_, rfl⟩
        rw [Set.mem_ofPred_eq] at hu ⊢
        rwa [← e.sum_comp] at hu
    have hfun : (fun m => (Module.finrank K (span K (v '' {u | ∑ i, u i ≤ m})) : ℚ)) = fun m =>
        (Module.finrank K (span K ((fun u : Fin (Fintype.card σ) → ℕ => v (u ∘ e)) ''
          {u | ∑ i, u i ≤ m})) : ℚ) := funext fun m => by rw [hset m]
    rw [hfun]
    exact h
  intro N v T hT
  let key : (Fin N → ℕ) → ℕ ×ₗ Lex (Fin N → ℕ) := fun u => toLex (∑ i, u i, toLex u)
  have hkey : Function.Injective key := fun u w h =>
    congrArg (fun p : ℕ ×ₗ Lex (Fin N → ℕ) => ofLex (ofLex p).2) h
  have hadd : ∀ {u w : Fin N → ℕ} (d : Fin N → ℕ), key w < key u → key (w + d) < key (u + d) := by
    intro u w d h
    simp only [key, Prod.Lex.toLex_lt_toLex, Pi.add_apply, sum_add_distrib, toLex_add] at h ⊢
    simpa using h
  set S : Set (Fin N → ℕ) := {u | v u ∈ span K (v '' {w | key w < key u})} with hSdef
  have hS : IsUpperSet S := by
    intro u w huw hu
    obtain ⟨d, rfl⟩ := exists_add_of_le huw
    obtain ⟨c, hc, hcu⟩ := hT d u
    have h1 : T d (v u) ∈ (span K (v '' {w | key w < key u})).map (T d) := mem_map_of_mem hu
    rw [map_span, hcu] at h1
    have h2 : span K (T d '' (v '' {w | key w < key u})) ≤
        span K (v '' {w | key w < key (u + d)}) := by
      refine span_le.2 ?_
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨c', -, hcw⟩ := hT d w
      rw [hcw]
      exact smul_mem _ _ (subset_span ⟨w + d, hadd d hw, rfl⟩)
    exact (smul_mem_iff _ hc).1 (h2 h1)
  obtain ⟨P, hP⟩ := isEventuallyPolynomial_numOutside hS
  refine ⟨P, ?_⟩
  filter_upwards [hP] with m hm
  have hfin : {u : Fin N → ℕ | ∑ i, u i ≤ m}.Finite :=
    Set.finite_coe_iff.1 (Finite.of_injective
      (fun u => (⟨u.1, Set.notMem_empty _, u.2⟩ : {u // u ∉ (∅ : Set (Fin N → ℕ)) ∧ ∑ i, u i ≤ m}))
      fun _ _ h => Subtype.ext (congrArg (fun p => p.1) h))
  have h := finrank_span_image_eq_card (K := K) v hkey hfin.toFinset fun u hu w hw => by
    rw [hfin.mem_toFinset] at hu ⊢
    rw [Prod.Lex.toLex_lt_toLex] at hw
    exact (hw.elim le_of_lt fun h => h.1.le).trans hu
  rw [hfin.coe_toFinset] at h
  rw [← hm, h]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun u => by
    rw [hfin.mem_toFinset]; rfl))

end Span

end Published3.Links
