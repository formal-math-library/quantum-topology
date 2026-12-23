import Canon.Lemmas.Lie.TwistedRMatrix.PrincipalGrading
import Canon.Lemmas.Lie.TwistedRMatrix.SimpleCoefficients

/-!
# The principal element of a torus

An element of the torus with a multiple of the degree has the value one on every simple weight. Its
values on all weights are integers with the sign of the weight, and a weight of value zero is zero.

## Main definitions

* `LieAlgebra.IsPrincipalElement`: the element.

## Main results

* `LieAlgebra.IsWeightOrder.loopWeight_le_span`: weight spaces are spanned by brackets with vectors
  of simple weight.
* `LieAlgebra.IsWeightOrder.exists_isPrincipalElement`: existence.
* `LieAlgebra.IsPrincipalElement.exists_int`, `LieAlgebra.IsPrincipalElement.pos_iff`: the values.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N M : ℕ} {V : ℤ → Submodule K L}
  {h : LieSubalgebra K L} {f : L × ℤ →+ ℚ} {s t u v x y : L} {m n : ℤ}

/-- An element of the torus with the value one on the simple weights, after the multiple `M / N` of
the degree. -/
structure IsPrincipalElement (N M : ℕ) (V : ℤ → Submodule K L) (h : LieSubalgebra K L)
    (f : L × ℤ →+ ℚ) (x : L) : Prop where
  order : IsWeightOrder N V h f
  ne_zero : M ≠ 0
  mem : x ∈ h
  apply_simple : ∀ q, IsSimpleWeight V h f q → killingForm K L q.1 x + q.2 * (M / N : K) = 1

variable [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K]

/-- A weight space is spanned by brackets with vectors of simple weight. -/
theorem IsWeightOrder.loopWeight_le_span (hf : IsWeightOrder N V h f) (ht : t ∈ h) :
    loopWeight V h t n ≤ Submodule.span K {z | ∃ q, IsSimpleWeight V h f q ∧
      ∃ e ∈ loopWeight V h q.1 q.2, ∃ y ∈ loopWeight V h (t - q.1) (n - q.2), ⁅e, y⁆ = z} := by
  have hV := hf.torus
  set W := Submodule.span K {z | ∃ q, IsSimpleWeight V h f q ∧
    ∃ e ∈ loopWeight V h q.1 q.2, ∃ y ∈ loopWeight V h (t - q.1) (n - q.2), ⁅e, y⁆ = z}
  have hle : W ≤ loopWeight V h t n := by
    rw [Submodule.span_le]
    rintro _ ⟨q, -, e, he, y, hy, rfl⟩
    simpa using hV.lie_mem_loopWeight he hy
  have hB := IsKilling.killingForm_nondegenerate K L
  refine fun x hx ↦ hV.grading.mem_of_orthogonal hB ⟨LieModule.traceForm_comm K L L⟩
    (fun w hw ↦ (mem_loopWeight.1 (hle hw)).1) (mem_loopWeight.1 hx).1 fun y hy h0 ↦ ?_
  -- the components of `y` are orthogonal too
  have hy' := hV.mem_iSup_inf_loopWeight (W := V (-n) ⊓ (killingForm K L).orthogonal W)
    (fun k hk z hz ↦ ⟨by simpa using hV.grading.lie_mem (hV.le_zero k hk) hz.1, fun w hw ↦ ?_⟩)
    inf_le_left ⟨hy, h0⟩
  · clear hy h0
    induction hy' using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | mem s z hz =>
      by_cases hst : t + s = 0
      · suffices z = 0 by rw [this, map_zero]
        refine eq_zero_of_lieSpan_eq_top
          (s := {e | ∃ q, IsSimpleWeight V h f q ∧ e ∈ loopWeight V h q.1 q.2})
          (hf.eq_top_of_simple_le fun q hq e he ↦ LieSubalgebra.subset_lieSpan ⟨q, hq, he⟩) ?_
        rintro e ⟨q, hq, he⟩
        by_contra hne
        have hbr := hV.lie_mem_loopWeight he hz.2
        obtain ⟨w, hw, hw0⟩ :=
          hV.exists_killingForm_ne_zero (h.add_mem hq.2.1.1.1 s.2) hbr hne
        refine hw0 ?_
        have hw' : w ∈ loopWeight V h (t - q.1) (n - q.2) := by
          rwa [show t - q.1 = -(q.1 + s) by rw [eq_neg_of_add_eq_zero_left hst]; abel,
            show n - q.2 = -(q.2 + -n) by ring]
        have h1 := hz.1.2 _ (Submodule.subset_span ⟨q, hq, e, he, w, hw', rfl⟩)
        change killingForm K L ⁅e, w⁆ z = 0 at h1
        rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply,
          neg_eq_zero, LieModule.traceForm_comm] at h1
        exact h1
      · exact hV.killingForm_eq_zero_of_add_ne_zero ht s.2 hx hz.2 hst
  · change killingForm K L w ⁅k, z⁆ = 0
    rw [← LieModule.traceForm_apply_lie_apply, ← lie_skew, map_neg, LinearMap.neg_apply,
      (mem_loopWeight.1 (hle hw)).2 k hk, map_smul, LinearMap.smul_apply, hz.2 w hw, smul_zero,
      neg_zero]

/-- There is a principal element. -/
theorem IsWeightOrder.exists_isPrincipalElement (hf : IsWeightOrder N V h f) :
    ∃ M x, IsPrincipalElement N M V h f x := by
  have : Fintype {a // IsSimpleWeight V h f a} := hf.finite_isSimpleWeight.fintype
  obtain ⟨c, hc, hcN⟩ := hf.exists_relation
  obtain ⟨q₀, hq₀⟩ := hf.exists_isSimpleWeight
  obtain ⟨x, hx, a, hxa⟩ := hf.isObtuseFamily.exists_apply_eq (fun q ↦ q.2.2.1.2) fun _ ↦ 1
  have hN : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hf.torus.grading.ne_zero
  have h1 : (N : K) * a = (∑ q, c q : ℕ) := by
    have e1 : ∑ q, (c q : K) * (killingForm K L q.1.1 x + q.1.2 * a) = (∑ q, c q : ℕ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hxa, mul_one]
    have e2 := congrArg (fun p ↦ killingForm K L p.1 x + p.2 * a) hcN
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, map_sum, map_nsmul,
      LinearMap.sum_apply, LinearMap.smul_apply, Int.cast_sum, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, map_zero, LinearMap.zero_apply, zero_add] at e2
    rw [← e2, ← e1]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  refine ⟨∑ q, c q, x, hf, (Finset.sum_pos (fun q _ ↦ hc q) ⟨⟨q₀, hq₀⟩, Finset.mem_univ _⟩).ne', hx,
    fun q hq ↦ ?_⟩
  rw [← h1, mul_div_cancel_left₀ _ hN]
  exact hxa ⟨q, hq⟩

namespace IsPrincipalElement

variable (hx : IsPrincipalElement N M V h f x)
include hx

omit [FiniteDimensional K L] [IsSimple K L] [IsAlgClosed K] in
/-- The values of a shift by the period. -/
theorem apply_add_period (n k : ℤ) :
    ((n + k * N : ℤ) : K) * (M / N : K) = n * (M / N : K) + k * M := by
  have hN : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hx.order.torus.grading.ne_zero
  push_cast
  field_simp

/-- The value of a nonzero positive weight is a positive integer. -/
theorem exists_nat (ht : IsPositiveWeight V h f (t, n)) (ht0 : t ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ killingForm K L t x + n * (M / N : K) = m := by
  have : Fintype {a // IsSimpleWeight V h f a} := hx.order.finite_isSimpleWeight.fintype
  obtain ⟨c, hc⟩ := hx.order.exists_coeff ht ht0
  refine ⟨∑ q, c q, Nat.pos_of_ne_zero fun h0 ↦ ht0 ?_, ?_⟩
  · rw [Finset.sum_eq_zero_iff] at h0
    have h1 := congrArg Prod.fst hc
    rw [Finset.sum_eq_zero fun q hq ↦ by rw [h0 q hq, zero_smul]] at h1
    exact h1.symm
  · have e2 := congrArg (fun p ↦ killingForm K L p.1 x + p.2 * (M / N : K)) hc
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, map_sum, map_nsmul,
      LinearMap.sum_apply, LinearMap.smul_apply, Int.cast_sum, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast] at e2
    rw [← e2, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_assoc, ← mul_add, hx.apply_simple q.1 q.2, mul_one]

/-- The value of a weight is an integer. -/
theorem exists_int (ht : IsLoopWeight V h t n) :
    ∃ m : ℤ, killingForm K L t x + n * (M / N : K) = m := by
  have key : ∀ {t n}, IsLoopWeight V h t n → t ≠ 0 →
      ∃ m : ℤ, killingForm K L t x + n * (M / N : K) = m := by
    intro t n ht ht0
    obtain ⟨m, ⟨k, hk⟩, hm⟩ := hx.order.exists_isPositiveWeight ht ht0
    obtain ⟨j, -, hj⟩ := hx.exists_nat hm ht0
    refine ⟨j - k * M, ?_⟩
    obtain rfl : m = n + k * N := by rw [mul_comm, ← hk]; ring
    rw [hx.apply_add_period] at hj
    push_cast
    linear_combination hj
  by_cases ht0 : t = 0
  · subst ht0
    obtain ⟨q, hq, hw⟩ : ∃ q, IsSimpleWeight V h f q ∧ IsLoopWeight V h (0 - q.1) (n - q.2) := by
      by_contra! h0
      refine ht.2 (eq_bot_iff.2 ((hx.order.loopWeight_le_span ht.1).trans ?_))
      rw [Submodule.span_le]
      rintro _ ⟨q, hq, e, -, y, hy, rfl⟩
      have hy0 : y = 0 := by
        by_contra hne
        exact h0 q hq (isLoopWeight_of_mem (h.sub_mem ht.1 hq.2.1.1.1) hy hne)
      simp [hy0]
    obtain ⟨m, hm⟩ := key hw (by rw [zero_sub]; exact neg_ne_zero.2 hq.1)
    refine ⟨m + 1, ?_⟩
    have h1 := hx.apply_simple q hq
    simp only [zero_sub, map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply] at hm ⊢
    push_cast at hm ⊢
    linear_combination hm + h1
  · exact key ht ht0

/-- A weight is positive when its value is. -/
theorem pos_iff (ht : IsLoopWeight V h t n)
    (hm : killingForm K L t x + n * (M / N : K) = m) : 0 < m ↔ 0 < f (t, n) := by
  have key : ∀ {t n} {m : ℤ}, IsLoopWeight V h t n →
      killingForm K L t x + n * (M / N : K) = m → 0 < f (t, n) → 0 < m := by
    intro t n m ht hm hpos
    by_cases ht0 : t = 0
    · subst ht0
      rw [weightOrder_apply_degree] at hpos
      have hn : 0 < n := by exact_mod_cast pos_of_mul_pos_left hpos hx.order.pos.le
      have hN : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hx.order.torus.grading.ne_zero
      have h1 : n * (M : ℤ) = m * N := by
        rw [map_zero, LinearMap.zero_apply, zero_add] at hm
        have : (n : K) * M = m * N := by rw [← hm]; field_simp
        exact_mod_cast this
      have h2 : 0 < n * (M : ℤ) := mul_pos hn (by have := hx.ne_zero; omega)
      rw [h1] at h2
      exact pos_of_mul_pos_left h2 (by positivity)
    · obtain ⟨k, hk, hk'⟩ := hx.exists_nat ⟨ht, hpos⟩ ht0
      have : (m : K) = (k : ℤ) := by rw [← hm, hk']; simp
      have : m = k := by exact_mod_cast this
      omega
  refine ⟨fun hpos ↦ ?_, key ht hm⟩
  by_contra hneg
  rcases (not_lt.1 hneg).eq_or_lt with h0 | h0
  · have h1 := hx.order.eq_zero_of_apply_eq_zero (a := (t, n)) ht h0
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h1
    have : (m : K) = 0 := by simpa using hm.symm
    have : m = 0 := by exact_mod_cast this
    omega
  · have h1 := key (t := -t) (n := -n) (m := -m) (hx.order.torus.isLoopWeight_neg ht) (by
      rw [map_neg, LinearMap.neg_apply]
      push_cast
      linear_combination -hm) (by
      rw [show ((-t, -n) : L × ℤ) = -(t, n) from rfl, map_neg]
      linarith)
    omega

/-- A weight of value zero is zero. -/
theorem eq_zero (ht : IsLoopWeight V h t n) (h0 : killingForm K L t x + n * (M / N : K) = 0) :
    t = 0 ∧ n = 0 := by
  refine Prod.mk_eq_zero.1 (hx.order.eq_zero_of_apply_eq_zero (a := (t, n)) ht ?_)
  have h1 := hx.pos_iff (m := 0) ht (by simpa using h0)
  have h2 := hx.pos_iff (m := 0) (hx.order.torus.isLoopWeight_neg ht) (by
    rw [map_neg, LinearMap.neg_apply]
    push_cast
    linear_combination -h0)
  rw [show ((-t, -n) : L × ℤ) = -(t, n) from rfl, map_neg] at h2
  simp only [lt_self_iff_false, false_iff, not_lt] at h1 h2
  linarith

/-- The weights of value one are the simple ones. -/
theorem isSimpleWeight (ht : IsLoopWeight V h t n)
    (h1 : killingForm K L t x + n * (M / N : K) = 1) : IsSimpleWeight V h f (t, n) := by
  have hpos := (hx.pos_iff (m := 1) ht (by simpa using h1)).1 one_pos
  refine ⟨?_, ⟨ht, hpos⟩, fun b c hb hc hbc ↦ ?_⟩
  · rintro rfl
    refine ht.2 (eq_bot_iff.2 ((hx.order.loopWeight_le_span ht.1).trans ?_))
    rw [Submodule.span_le]
    rintro _ ⟨q, hq, e, -, y, hy, rfl⟩
    have hy0 : y = 0 := by
      by_contra hne
      have hw := isLoopWeight_of_mem (h.sub_mem ht.1 hq.2.1.1.1) hy hne
      have h2 := hx.apply_simple q hq
      refine hq.1 ?_
      have h3 := (hx.eq_zero hw (by
        simp only [map_sub, map_zero, LinearMap.sub_apply, LinearMap.zero_apply] at h1 ⊢
        push_cast
        linear_combination h1 - h2)).1
      simpa using h3
    simp [hy0]
  · obtain ⟨i, hi⟩ := hx.exists_int hb.1
    obtain ⟨j, hj⟩ := hx.exists_int hc.1
    have hi0 := (hx.pos_iff hb.1 hi).2 hb.2
    have hj0 := (hx.pos_iff hc.1 hj).2 hc.2
    have h2 : ((i + j : ℤ) : K) = (1 : ℤ) := by
      obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hbc
      push_cast at h1 ⊢
      rw [← hi, ← hj, ← h1, map_add, LinearMap.add_apply]
      ring
    have : i + j = 1 := by exact_mod_cast h2
    omega

end IsPrincipalElement

end LieAlgebra
