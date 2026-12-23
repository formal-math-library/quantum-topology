/-
Expansions of invariant elements of the group ring in irreducible characters.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Simple
import Canon.RootSystem.AdamsOperation

/-!
# Expansions in irreducible characters

An element of the group ring of the integral weights that is invariant under the reflections of
the Weyl group is a unique integer combination of the characters of the irreducible modules of
dominant integral highest weight.  The images of these characters under Adams operations are
such elements.

## Main statements

* `LieAlgebra.IsKilling.exists_eq_sum_smul_highestWeightCharacter`: existence.
* `LieAlgebra.IsKilling.eq_of_sum_smul_highestWeightCharacter_eq`: uniqueness.
* `LieAlgebra.IsKilling.existsUnique_adamsOperation_highestWeightCharacter`: the expansion of
  an Adams operation.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

open formalCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {μ : Dual K H}

/-- A form with integer values at the coroots takes an integer at the sum of the positive
coroots. -/
theorem exists_int_sumPosCoroot {ν : Dual K H} (hν : ∀ α : H.root, ∃ z : ℤ, ν (coroot α.1) = z) :
    ∃ z : ℤ, ν (sumPosCoroot H b) = z := by
  classical
  choose z hz using hν
  refine ⟨∑ α : H.root with b.IsPos α, z α, ?_⟩
  rw [sumPosCoroot, map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun α _ => hz α

variable (b) in
/-- The coefficient of a character at a form is the dimension of a weight space. -/
theorem coeff_highestWeightCharacter (hμ : IsDominantWeight H b μ) (ν : Dual K H) :
    (highestWeightCharacter H b μ).coeff ν =
      finrank K (weightSpace H (ShiftedSimpleModule H b (μ + halfSumPos H b)) ν) := by
  have := finiteDimensional_shiftedSimpleModule H hμ
  exact coeff_formalCharacter ν

/-- The highest weight has multiplicity one. -/
theorem coeff_highestWeightCharacter_self (hμ : IsDominantWeight H b μ) :
    (highestWeightCharacter H b μ).coeff μ = 1 := by
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_shiftedSimpleModule H b μ
  have := isSimpleModule_shiftedSimpleModule H b (μ + halfSumPos H b)
  rw [coeff_highestWeightCharacter b hμ, finrank_weightSpace_highest hn hh
    (fun m => IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m) hg,
    Nat.cast_one]

/-- The weights of `V_μ` are `μ` and forms lower than `μ`. -/
theorem eq_or_exists_pos_of_coeff_ne_zero (hμ : IsDominantWeight H b μ) {ν : Dual K H}
    (hν : (highestWeightCharacter H b μ).coeff ν ≠ 0) :
    ν = μ ∨ ∃ n : ℕ, 0 < n ∧ ν (sumPosCoroot H b) = μ (sumPosCoroot H b) - 2 * n := by
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_shiftedSimpleModule H b μ
  have := isSimpleModule_shiftedSimpleModule H b (μ + halfSumPos H b)
  refine eq_or_exists_pos_of_weightSpace_ne_bot hn hh
    (fun m => IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m)
    fun hbot => hν ?_
  rw [coeff_highestWeightCharacter b hμ, hbot, finrank_bot, Nat.cast_zero]

/-- The weights of `V_μ` are integral. -/
theorem exists_int_of_coeff_ne_zero (hμ : IsDominantWeight H b μ) {ν : Dual K H}
    (hν : (highestWeightCharacter H b μ).coeff ν ≠ 0) (α : H.root) :
    ∃ z : ℤ, ν (coroot α.1) = z := by
  have := finiteDimensional_shiftedSimpleModule H hμ
  refine exists_int_of_weightSpace_ne_bot' (V := ShiftedSimpleModule H b (μ + halfSumPos H b))
    (fun hbot => hν ?_) α
  rw [coeff_highestWeightCharacter b hμ, hbot, finrank_bot, Nat.cast_zero]

/-- The character of `V_μ` is invariant under the reflections of the Weyl group. -/
theorem coeff_highestWeightCharacter_reflection (hμ : IsDominantWeight H b μ) (α : H.root)
    (ν : Dual K H) :
    (highestWeightCharacter H b μ).coeff ((rootSystem H).reflection α ν) =
      (highestWeightCharacter H b μ).coeff ν := by
  have := finiteDimensional_shiftedSimpleModule H hμ
  rw [coeff_highestWeightCharacter b hμ, coeff_highestWeightCharacter b hμ,
    finrank_weightSpace_reflection]

variable (b) in
/-- An invariant element without dominant weights is zero. -/
theorem eq_zero_of_forall_not_isDominantWeight {F : AddMonoidAlgebra ℤ (Dual K H)}
    (hint : ∀ ν, F.coeff ν ≠ 0 → ∀ α : H.root, ∃ z : ℤ, ν (coroot α.1) = z)
    (hinv : ∀ (α : H.root) ν, F.coeff ((rootSystem H).reflection α ν) = F.coeff ν)
    (hdom : ∀ ν, IsDominantWeight H b ν → F.coeff ν = 0) : F = 0 := by
  classical
  by_contra hF
  choose! z hz using fun ν (hν : F.coeff ν ≠ 0) =>
    exists_int_sumPosCoroot (b := b) (hint ν hν)
  have hne : F.coeff.support.Nonempty := by
    refine Finsupp.support_nonempty_iff.2 fun h0 => hF ?_
    ext ν
    simp [h0]
  obtain ⟨ν, hν, hmax⟩ := Finset.exists_max_image F.coeff.support z hne
  rw [Finsupp.mem_support_iff] at hν
  choose w hw using hint ν hν
  refine hν (hdom ν fun α hα => ⟨(w α).toNat, ?_⟩)
  suffices 0 ≤ w α by rw [hw, ← Int.cast_natCast (R := K), Int.toNat_of_nonneg this]
  by_contra hneg
  have hν' : F.coeff ((rootSystem H).reflection α ν) ≠ 0 := by rwa [hinv]
  have h1 : (z ν : K) - w α * (2 * (b.height α : K)) = z ((rootSystem H).reflection α ν) := by
    rw [← hz _ hν', RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      root_apply_sum_coroot, show (rootSystem H).coroot' α ν = (w α : K) from hw α, hz _ hν,
      smul_eq_mul]
  have h2 : ((z ν - w α * (2 * b.height α) : ℤ) : K) =
      ((z ((rootSystem H).reflection α ν) : ℤ) : K) := by
    rw [← h1]
    push_cast
    ring
  have h3 := Int.cast_injective h2
  have h4 := hmax _ (Finsupp.mem_support_iff.2 hν')
  have h5 : 0 < b.height α := hα
  nlinarith

variable (b) in
/-- **An invariant element is a combination of irreducible characters.** -/
theorem exists_eq_sum_smul_highestWeightCharacter {F : AddMonoidAlgebra ℤ (Dual K H)}
    (hint : ∀ ν, F.coeff ν ≠ 0 → ∀ α : H.root, ∃ z : ℤ, ν (coroot α.1) = z)
    (hinv : ∀ (α : H.root) ν, F.coeff ((rootSystem H).reflection α ν) = F.coeff ν) :
    ∃ c : Dual K H →₀ ℤ, (∀ ν ∈ c.support, IsDominantWeight H b ν) ∧
      F = c.sum fun ν a => a • highestWeightCharacter H b ν := by
  classical
  suffices ∀ (M : ℕ) (F : AddMonoidAlgebra ℤ (Dual K H)),
      (∀ ν, F.coeff ν ≠ 0 → ∀ α : H.root, ∃ z : ℤ, ν (coroot α.1) = z) →
      (∀ (α : H.root) ν, F.coeff ((rootSystem H).reflection α ν) = F.coeff ν) →
      (∀ ν, F.coeff ν ≠ 0 → IsDominantWeight H b ν → ∃ m < M, ν (sumPosCoroot H b) = (m : ℕ)) →
      ∃ c : Dual K H →₀ ℤ, (∀ ν ∈ c.support, IsDominantWeight H b ν) ∧
        F = c.sum fun ν a => a • highestWeightCharacter H b ν by
    choose! m hm using fun ν (hν : IsDominantWeight H b ν) => hν.exists_nat_sumPosCoroot
    exact this (F.coeff.support.sup m + 1) F hint hinv fun ν hν hd =>
      ⟨m ν, Nat.lt_succ_of_le (Finset.le_sup (Finsupp.mem_support_iff.2 hν)), hm ν hd⟩
  intro M
  induction M with
  | zero =>
    intro F hint hinv hlt
    refine ⟨0, by simp, ?_⟩
    rw [Finsupp.sum_zero_index]
    refine eq_zero_of_forall_not_isDominantWeight b hint hinv fun ν hd => by_contra fun hν => ?_
    obtain ⟨m, hm, -⟩ := hlt ν hν hd
    omega
  | succ M ih =>
    intro F hint hinv hlt
    set T := F.coeff.support.filter fun ν =>
      IsDominantWeight H b ν ∧ ν (sumPosCoroot H b) = (M : ℕ) with hT
    set c₁ : Dual K H →₀ ℤ := ∑ τ ∈ T, Finsupp.single τ (F.coeff τ) with hc₁
    set S := ∑ τ ∈ T, F.coeff τ • highestWeightCharacter H b τ with hS
    have hTd : ∀ τ ∈ T, IsDominantWeight H b τ := fun τ hτ => (Finset.mem_filter.1 hτ).2.1
    have hcoeff : ∀ ν, (F - S).coeff ν =
        F.coeff ν - ∑ τ ∈ T, F.coeff τ * (highestWeightCharacter H b τ).coeff ν := by
      intro ν
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hS, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
      simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    refine Exists.elim (ih (F - S) (fun ν hν α => ?_) (fun α ν => ?_) fun ν hν hd => ?_)
      fun c ⟨hc, hFc⟩ => ?_
    · rw [hcoeff] at hν
      by_cases h : F.coeff ν = 0
      · rw [h, zero_sub, neg_ne_zero] at hν
        obtain ⟨τ, hτ, hτν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
        exact exists_int_of_coeff_ne_zero (hTd τ hτ) (right_ne_zero_of_mul hτν) α
      · exact hint ν h α
    · rw [hcoeff, hcoeff, hinv]
      refine congrArg (F.coeff ν - ·) (Finset.sum_congr rfl fun τ hτ => ?_)
      rw [coeff_highestWeightCharacter_reflection (hTd τ hτ)]
    · obtain ⟨m, hm⟩ := hd.exists_nat_sumPosCoroot
      refine ⟨m, ?_, hm⟩
      by_contra hle
      refine hν ?_
      rw [hcoeff]
      have key : ∀ τ ∈ T, τ ≠ ν → (highestWeightCharacter H b τ).coeff ν = 0 := by
        intro τ hτ hne
        by_contra h
        rcases eq_or_exists_pos_of_coeff_ne_zero (hTd τ hτ) h with rfl | ⟨k, hk, hval⟩
        · exact hne rfl
        · rw [hm, (Finset.mem_filter.1 hτ).2.2] at hval
          have : ((m + 2 * k : ℕ) : K) = (M : ℕ) := by push_cast; linear_combination hval
          have := Nat.cast_injective this
          omega
      by_cases hνT : ν ∈ T
      · rw [Finset.sum_eq_single_of_mem ν hνT fun τ hτ hne => by rw [key τ hτ hne, mul_zero],
          coeff_highestWeightCharacter_self hd, mul_one, sub_self]
      · rw [Finset.sum_eq_zero fun τ hτ => by
          rw [key τ hτ fun e => hνT (e ▸ hτ), mul_zero], sub_zero]
        by_contra h
        obtain ⟨m', hm', hval⟩ := hlt ν h hd
        obtain rfl : m' = m := Nat.cast_injective (R := K) (hval.symm.trans hm)
        obtain rfl : m' = M := by omega
        exact hνT (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hd, hm⟩)
    · refine ⟨c + c₁, fun ν hν => ?_, ?_⟩
      · rcases Finset.mem_union.1 (Finsupp.support_add hν) with h | h
        · exact hc ν h
        · obtain ⟨τ, hτ, hντ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
          rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hντ)]
          exact hTd τ hτ
      · rw [Finsupp.sum_add_index' (h := fun ν (a : ℤ) => a • highestWeightCharacter H b ν)
            (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _, hc₁,
          ← Finsupp.sum_finsetSum_index (h := fun ν a => a • highestWeightCharacter H b ν)
            (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _, ← hFc]
        simp only [zero_smul, Finsupp.sum_single_index]
        rw [← hS, sub_add_cancel]

/-- **The combination of irreducible characters is unique.** -/
theorem eq_of_sum_smul_highestWeightCharacter_eq {c c' : Dual K H →₀ ℤ}
    (hc : ∀ ν ∈ c.support, IsDominantWeight H b ν) (hc' : ∀ ν ∈ c'.support, IsDominantWeight H b ν)
    (h : (c.sum fun ν a => a • highestWeightCharacter H b ν) =
      c'.sum fun ν a => a • highestWeightCharacter H b ν) : c = c' := by
  classical
  rw [← sub_eq_zero]
  by_contra hne
  have hd : ∀ ν ∈ (c - c').support, IsDominantWeight H b ν := fun ν hν =>
    (Finset.mem_union.1 (Finsupp.support_sub hν)).elim (hc ν) (hc' ν)
  have h0 : ((c - c').sum fun ν a => a • highestWeightCharacter H b ν) = 0 := by
    rw [Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _, h, sub_self]
  choose! m hm using fun ν (hν : IsDominantWeight H b ν) => hν.exists_nat_sumPosCoroot
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image (c - c').support m
    (Finsupp.support_nonempty_iff.2 hne)
  refine Finsupp.mem_support_iff.1 hμ ?_
  have h1 := congrArg (fun E => (AddMonoidAlgebra.coeff E) μ) h0
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single_of_mem μ hμ, coeff_highestWeightCharacter_self (hd μ hμ), mul_one] at h1
  · exact h1
  intro τ hτ hτμ
  suffices (highestWeightCharacter H b τ).coeff μ = 0 by rw [this, mul_zero]
  by_contra hcoeff
  rcases eq_or_exists_pos_of_coeff_ne_zero (hd τ hτ) hcoeff with rfl | ⟨k, hk, hval⟩
  · exact hτμ rfl
  · rw [hm μ (hd μ hμ), hm τ (hd τ hτ)] at hval
    have : ((m μ + 2 * k : ℕ) : K) = (m τ : ℕ) := by push_cast; linear_combination hval
    have := Nat.cast_injective this
    have := hmax τ hτ
    omega

/-- **Adams operations expand in irreducible characters.**  The image of the
character of `V_μ` under `ψ_m` is a unique integer combination of such characters. -/
theorem existsUnique_adamsOperation_highestWeightCharacter (m : ℕ)
    (hμ : IsDominantWeight H b μ) :
    ∃! c : Dual K H →₀ ℤ, (∀ ν ∈ c.support, IsDominantWeight H b ν) ∧
      AddMonoidAlgebra.adamsOperation m (highestWeightCharacter H b μ) =
        c.sum fun ν a => a • highestWeightCharacter H b ν := by
  classical
  set E := highestWeightCharacter H b μ
  set F := AddMonoidAlgebra.adamsOperation m E with hF
  suffices h : (∀ τ, F.coeff τ ≠ 0 → ∀ α : H.root, ∃ z : ℤ, τ (coroot α.1) = z) ∧
      ∀ (α : H.root) τ, F.coeff ((rootSystem H).reflection α τ) = F.coeff τ by
    obtain ⟨c, hc, hFc⟩ := exists_eq_sum_smul_highestWeightCharacter b (F := F) h.1 h.2
    exact ⟨c, ⟨hc, hFc⟩, fun c' ⟨hc', hFc'⟩ =>
      eq_of_sum_smul_highestWeightCharacter_eq hc' hc (hFc'.symm.trans hFc)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ τ : Dual K H, τ ≠ 0 → F.coeff τ = 0 := fun τ hτ =>
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨ν, hν⟩ => hτ (by simpa using hν.symm)
    refine ⟨fun τ hτ α => ⟨0, ?_⟩, fun α τ => ?_⟩
    · rw [show τ = 0 from by_contra fun h => hτ (h0 τ h)]
      simp
    · rcases eq_or_ne τ 0 with rfl | hne
      · rw [map_zero]
      · rw [h0 τ hne, h0 _ fun h => hne ?_]
        simpa using congrArg ((rootSystem H).reflection α).symm h
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hinj : Function.Injective fun ν : Dual K H => m • ν := fun ν ν' h => by
    refine smul_right_injective (Dual K H) hmK ?_
    simpa only [Nat.cast_smul_eq_nsmul] using h
  have hmul : ∀ ν, F.coeff (m • ν) = E.coeff ν := fun ν =>
    Finsupp.mapDomain_apply hinj E.coeff ν
  have hnot : ∀ τ, (∀ ν : Dual K H, m • ν ≠ τ) → F.coeff τ = 0 := fun τ hτ =>
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨ν, hν⟩ => hτ ν hν
  refine ⟨fun τ hτ α => ?_, fun α τ => ?_⟩
  · by_cases h : ∀ ν : Dual K H, m • ν ≠ τ
    · exact absurd (hnot τ h) hτ
    push Not at h
    obtain ⟨ν, rfl⟩ := h
    rw [hmul] at hτ
    obtain ⟨z, hz⟩ := exists_int_of_coeff_ne_zero hμ hτ α
    exact ⟨m * z, by rw [LinearMap.smul_apply, hz, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]⟩
  · by_cases h : ∀ ν : Dual K H, m • ν ≠ τ
    · rw [hnot τ h, hnot _ fun ν hν => h ((rootSystem H).reflection α ν) ?_]
      rw [← map_nsmul, hν, RootPairing.reflection_same]
    push Not at h
    obtain ⟨ν, rfl⟩ := h
    rw [map_nsmul, hmul, hmul, coeff_highestWeightCharacter_reflection hμ]

end LieAlgebra.IsKilling

end
