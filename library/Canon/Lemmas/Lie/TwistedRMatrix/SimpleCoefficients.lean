import Canon.Lemmas.Lie.TwistedRMatrix.SimpleWeights

/-!
# Coefficients of the positive weights

The simple weights of an additive function on the weights of the loop algebra form a finite obtuse
family. The nonzero positive weights are combinations of them with natural coefficients, and so is
the weight zero in the degree of the period, with positive coefficients.

## Main results

* `LieAlgebra.IsWeightOrder.finite_isSimpleWeight`: there are finitely many simple weights.
* `LieAlgebra.IsWeightOrder.isObtuseFamily`: they are an obtuse family.
* `LieAlgebra.IsWeightOrder.exists_coeff`: the coefficients of a positive weight.
* `LieAlgebra.IsWeightOrder.exists_relation`: the coefficients of the period.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N : ℕ} {V : ℤ → Submodule K L}
  {h : LieSubalgebra K L} {f : L × ℤ →+ ℚ} [FiniteDimensional K L] [IsAlgClosed K]

namespace IsWeightOrder

variable (hf : IsWeightOrder N V h f)
include hf

omit [FiniteDimensional K L] [IsAlgClosed K] in
/-- The value of a simple weight is less than that of the period. -/
theorem apply_lt_period {a : L × ℤ} (ha : IsSimpleWeight V h f a) : f a < f (0, (N : ℤ)) := by
  by_contra! hle
  have hw : IsLoopWeight V h (a - (0, (N : ℤ))).1 (a - (0, (N : ℤ))).2 := by
    simpa using (hf.torus.isLoopWeight_iff_of_dvd (m := a.2 - N) (n := a.2) (by simp)).2 ha.2.1.1
  have hp := hf.isLoopWeight_period 1
  rcases hle.lt_or_eq with hlt | heq
  · exact ha.2.2 _ (0, (N : ℤ)) ⟨hw, by rw [map_sub]; linarith⟩ ⟨by simpa using hp, hf.period_pos⟩
      (sub_add_cancel _ _)
  · have h1 := congrArg Prod.fst (hf.eq_zero_of_apply_eq_zero hw (by rw [map_sub, heq, sub_self]))
    exact ha.1 (by simpa using h1)

/-- There are finitely many simple weights. -/
theorem finite_isSimpleWeight [IsKilling K L] : {a | IsSimpleWeight V h f a}.Finite := by
  have hfin := hf.torus.finite_isLoopWeight
  refine (hfin.biUnion (t := fun t ↦ (fun n : ℤ ↦ (t, n)) ''
    Set.Ioo (-⌈f (t, 0) / f (0, 1)⌉ - 1) (⌈(f (0, (N : ℤ)) - f (t, 0)) / f (0, 1)⌉ + 1))
    fun t _ ↦ (Set.finite_Ioo _ _).image _).subset ?_
  rintro ⟨t, n⟩ ha
  have hpos := hf.pos
  have h1 : f (t, n) = f (t, 0) + n * f (0, 1) := by
    rw [← weightOrder_apply_degree, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h2 := ha.2.1.2
  have h3 := hf.apply_lt_period ha
  rw [h1] at h2 h3
  refine Set.mem_biUnion (x := t) ⟨n, ha.2.1.1⟩ ⟨n, ⟨?_, ?_⟩, rfl⟩
  · have h4 := Int.le_ceil (f (t, 0) / f (0, 1))
    rw [div_le_iff₀ hpos] at h4
    have : (0 : ℚ) < n + ⌈f (t, 0) / f (0, 1)⌉ + 1 := by
      by_contra! hneg
      nlinarith
    have : (0 : ℤ) < n + ⌈f (t, 0) / f (0, 1)⌉ + 1 := by exact_mod_cast this
    omega
  · have h4 := Int.le_ceil ((f (0, (N : ℤ)) - f (t, 0)) / f (0, 1))
    rw [div_le_iff₀ hpos] at h4
    have : (n : ℚ) < ⌈(f (0, (N : ℤ)) - f (t, 0)) / f (0, 1)⌉ + 1 := by
      by_contra! hneg
      nlinarith
    exact_mod_cast this

/-- The simple weights are an obtuse family. -/
theorem isObtuseFamily [IsSimple K L] [CharZero K] :
    IsObtuseFamily N V h fun a : {a // IsSimpleWeight V h f a} ↦ a.1.1 where
  torus := hf.torus
  mem a := a.2.2.1.1.1
  exists_rat a _ _ hs := hf.torus.exists_rat_killingForm a.2.2.1.1 hs
  exists_rat_self a := hf.torus.exists_rat_killingForm a.2.2.1.1 a.2.2.1.1
  exists_rat_nonpos a b hab := hf.exists_rat_nonpos a.2 b.2 fun e ↦ hab (Subtype.ext e)
  eq_univ S hS horth := Set.eq_univ_of_forall fun b ↦ by
    obtain ⟨c, hc, hcb⟩ : b.1 ∈ Subtype.val '' S := hf.mem_of_orthogonal (hS.image _)
      (by rintro _ ⟨a, -, rfl⟩; exact a.2)
      (by rintro _ ⟨a, ha, rfl⟩ b hb hbS; exact horth a ha ⟨b, hb⟩ fun h ↦ hbS ⟨_, h, rfl⟩) b.2
    rwa [← Subtype.ext hcb]

variable [Fintype {a // IsSimpleWeight V h f a}]

/-- The natural coefficients of a nonzero positive weight. -/
theorem exists_coeff [IsKilling K L] [CharZero K] {a : L × ℤ} (ha : IsPositiveWeight V h f a)
    (h0 : a.1 ≠ 0) : ∃ c : {a // IsSimpleWeight V h f a} → ℕ, ∑ q, c q • q.1 = a := by
  classical
  have hs : ∀ q : {a // IsSimpleWeight V h f a}, ∀ n : ℕ,
      ∑ p, (Pi.single q n : {a // IsSimpleWeight V h f a} → ℕ) p • p.1 = n • q.1 := fun q n ↦ by
    rw [Finset.sum_eq_single q (fun p _ hp ↦ by rw [Pi.single_eq_of_ne hp, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ q) h), Pi.single_eq_same]
  refine hf.induction_positive (p := fun a ↦ ∃ c : {a // IsSimpleWeight V h f a} → ℕ,
    ∑ q, c q • q.1 = a) (fun q hq ↦ ⟨Pi.single ⟨q, hq⟩ 1, by rw [hs, one_smul]⟩) ?_ ha h0
  rintro a q n - hq - - - ⟨c, hc⟩
  refine ⟨c + Pi.single ⟨q, hq⟩ n, ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hs, hc, sub_add_cancel]

/-- The weight zero in the degree of the period is a combination of the simple weights with positive
coefficients. -/
theorem exists_relation [IsSimple K L] [CharZero K] :
    ∃ c : {a // IsSimpleWeight V h f a} → ℕ, (∀ q, 0 < c q) ∧ ∑ q, c q • q.1 = (0, (N : ℤ)) := by
  obtain ⟨t, n, ht, ht0⟩ := hf.exists_isLoopWeight_ne_zero
  obtain ⟨k, hk, hk0, hkN⟩ := hf.exists_period ht ht0
  set m := n + k * N with hm
  obtain ⟨c, hc⟩ := hf.exists_coeff (a := (t, m)) ⟨hk, hk0⟩ ht0
  have hw : IsLoopWeight V h (-t) (-m + N) :=
    (hf.torus.isLoopWeight_iff_of_dvd (by simp)).2 (hf.torus.isLoopWeight_neg hk)
  have hsum : ((t, m) : L × ℤ) + (-t, -m + N) = (0, (N : ℤ)) := by simp
  obtain ⟨d, hd⟩ := hf.exists_coeff (a := (-t, -m + N)) ⟨hw, by
    have := congrArg f hsum
    rw [map_add] at this
    linarith⟩ (neg_ne_zero.2 ht0)
  have hcd : ∑ q, (c + d) q • q.1 = (0, (N : ℤ)) := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, hd, hsum]
  refine ⟨c + d, fun q ↦ ?_, hcd⟩
  have hrel : ∑ q, (((c + d) q : ℚ) : K) • q.1.1 = 0 := by
    have h1 := congrArg Prod.fst hcd
    rw [Prod.fst_sum] at h1
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans h1
    rw [Rat.cast_natCast, Nat.cast_smul_eq_nsmul, Prod.smul_fst]
  rcases hf.isObtuseFamily.forall_pos_of_nonneg (fun q ↦ Nat.cast_nonneg _) hrel with h1 | h1
  · exact_mod_cast h1 q
  · have h2 := congrArg Prod.snd hcd
    rw [Prod.snd_sum, Finset.sum_eq_zero fun q _ ↦ by
      rw [show (c + d) q = 0 by exact_mod_cast h1 q, zero_smul, Prod.snd_zero]] at h2
    exact absurd (Nat.cast_eq_zero.1 h2.symm) hf.torus.grading.ne_zero

end IsWeightOrder

end LieAlgebra
