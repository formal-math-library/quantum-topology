/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.Expansion

/-!
# Which expansions at a bipartite block are cluster variables

On a definite bipartite block every expansion is a monomial in a cluster reached by mutations
inside the block, times a Laurent monomial in the members outside it.  It has a single factor in
the block exactly when the exponents are an almost positive root: the negative of a unit vector,
or a vector of square length two without negative coordinates.

## Main definitions

* `FurtherTheorems.HernandezLeclerc.IsAlmostPositive`,
  `FurtherTheorems.HernandezLeclerc.HasRootExpansion`.

## Main statements

* `FurtherTheorems.HernandezLeclerc.hasRootExpansion`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclerc

open Cluster SkewSymmetrizableSeed Finset

variable {m : ℕ} {ex : Finset (Fin m)} {a : ex → ex → ℕ} {g : (ex → ℤ) → (ex → ℕ) → ℕ}
  {J : Finset ex} {ε γ : ex → ℤ} {B : Matrix (Fin m) ex ℤ}

/-- The form at the difference of a vector and a unit vector. -/
theorem blockForm_sub_single (hsymm : ∀ k ∈ J, ∀ l ∈ J, a l k = a k l) {t : ex} (ht : t ∈ J)
    (h0 : a t t = 0) :
    blockForm a J (γ - Pi.single t 1) =
      blockForm a J γ + 2 - 2 * (2 * γ t - ∑ l ∈ J, (a l t : ℤ) * γ l) := by
  set δ : ex → ℤ := Pi.single t 1 with hδ
  have hδt : ∀ f : ex → ℤ, ∑ k ∈ J, δ k * f k = f t := fun f => by
    rw [sum_eq_single_of_mem t ht fun l _ hl => by simp [hδ, hl]]
    simp [hδ]
  have h1 : ∀ k, ∑ l ∈ J, (a l k : ℤ) * (γ l - δ l) = ∑ l ∈ J, (a l k : ℤ) * γ l - a t k :=
    fun k => by
      simp only [mul_sub, sum_sub_distrib, mul_comm _ (δ _)]
      rw [hδt fun l => (a l k : ℤ)]
  have h2 : ∑ k ∈ J, γ k * (a t k : ℤ) = ∑ l ∈ J, (a l t : ℤ) * γ l :=
    sum_congr rfl fun k hk => by rw [hsymm k hk t ht, mul_comm]
  have h4 : blockForm a J (γ - δ) = blockForm a J γ - ∑ k ∈ J, δ k * (2 * γ k) +
      ∑ k ∈ J, γ k * (a t k : ℤ) -
      ∑ k ∈ J, δ k * (2 * (γ k - δ k) - (∑ l ∈ J, (a l k : ℤ) * γ l - a t k)) := by
    simp only [blockForm, Pi.sub_apply, h1, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [h4, hδt fun k => 2 * γ k, h2,
    hδt fun k => 2 * (γ k - δ k) - (∑ l ∈ J, (a l k : ℤ) * γ l - a t k), h0,
    show δ t = 1 from Pi.single_eq_same _ _]
  push_cast
  ring

/-- A vector of square length two with positive coordinates on a definite block stays non-negative
under the reflection at one part, unless it is a unit vector there. -/
theorem blockReflect_nonneg (hdef : IsDefiniteBlock a J) (hB : IsBipartiteBlock a J ε B)
    (hγ : ∀ k ∈ J, 0 < γ k) (h2 : blockForm a J γ = 2)
    (hne : ∀ t ∈ J, ε t = 1 → ∃ k ∈ J, γ k ≠ (Pi.single t 1 : ex → ℤ) k) (k : ex) (hk : k ∈ J) :
    0 ≤ blockReflect a J ε γ k := by
  rw [blockReflect]
  split_ifs with h
  · have h0 : a k k = 0 := hB.eq_zero_of_sign_eq hk hk rfl
    obtain ⟨l, hl, hlk⟩ := hne k hk h.2
    have h3 := hdef (γ - Pi.single k 1) ⟨l, hl, sub_ne_zero.2 hlk⟩
    rw [blockForm_sub_single hB.symm hk h0, h2] at h3
    have := hγ k hk
    omega
  · exact (hγ k hk).le

/-- In a cluster reached by mutations at other labels, the expansion of the rest of a block has no
power of a dropped member. -/
theorem exponent_eq_zero_of_erase (hg : IsExpansionRule a g) (hB : IsBipartiteBlock a J ε B)
    {k : ex} (hk : k ∈ J) {w : List ex} (hw : ∀ i ∈ w, i ≠ k) {e : Fin m → ℤ}
    (heq : ∀ (F : Type) [Field F] (X : Fin m → F), IsPositiveFamily X →
      blockExpansion g (J.erase k) γ ε (X, B) = ∏ l, (mutateAlong w (X, B)).1 l ^ e l) :
    e k = 0 := by
  set x₀ : Fin m → FractionRing (MvPolynomial (Fin m) ℚ) := fun i =>
    algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.X i)
  have hX0 : ∀ i, HasTropicalValue (k : Fin m) (x₀ i) (if i = (k : Fin m) then 1 else 0) :=
    fun i => hasTropicalValue_X _ i
  have hfin : ∀ i, HasTropicalValue (k : Fin m) ((mutateAlong w (x₀, B)).1 i)
      (if i = (k : Fin m) then 1 else 0) := by
    clear heq
    induction w using List.reverseRecOn with
    | nil => exact hX0
    | append_singleton w i ihw =>
      intro l
      rw [mutateAlong_concat]
      exact hasTropicalValue_mutationAt (Subtype.coe_injective.ne (hw i (by simp)))
        (ihw fun j hj => hw j (by simp [hj])) l
  have h1 := hasTropicalValue_prod_zpow univ e fun i _ => hfin i
  rw [← heq _ x₀ isPositiveFamily_X] at h1
  have hu : ∀ l ∈ J.erase k, HasTropicalValue (k : Fin m) (bipartiteVar ε (x₀, B) l)
      (a k l) := fun l hl => by
    have h := hasTropicalValue_prod_zpow univ (fun i => ε l * B i l) fun i _ => hX0 i
    simpa [bipartiteVar, hB.entry l (mem_of_mem_erase hl) k hk] using h
  have hterm : ∀ β : ex → ℕ, g γ β ≠ 0 → HasTropicalValue (k : Fin m)
      ((g γ β : FractionRing (MvPolynomial (Fin m) ℚ)) *
        ∏ l ∈ J.erase k, bipartiteVar ε (x₀, B) l ^ β l)
      (∑ l ∈ J.erase k, (β l : ℤ) * a k l) := fun β hβ => by
    have h := (hasTropicalValue_natCast (k : Fin m) hβ).mul
      (hasTropicalValue_prod_zpow (J.erase k) (fun l => (β l : ℤ)) hu)
    simpa using h
  have hP : HasTropicalValue (k : Fin m)
      (∏ l ∈ J.erase k, x₀ (l : Fin m) ^ (-γ l)) 0 := by
    have h := hasTropicalValue_prod_zpow (J.erase k) (fun l => -γ l) fun l _ => hX0 (l : Fin m)
    rwa [sum_eq_zero fun l hl => by
      rw [if_neg (Subtype.coe_injective.ne (ne_of_mem_erase hl)), mul_zero]] at h
  have hsum := hasTropicalValue_sum ((expansionBox (J.erase k) γ).filter fun β => g γ β ≠ 0)
    (fun β hβ => hterm β (mem_filter.1 hβ).2) (v := 0)
    (fun β _ => sum_nonneg fun l _ => by positivity)
    (i₀ := 0) (mem_filter.2 ⟨zero_mem_expansionBox _ _, by rw [hg.zero]; exact one_ne_zero⟩)
    (by simp)
  rw [sum_filter_of_ne fun β _ hβ => (show g γ β ≠ 0 from fun h0 => hβ (by
    rw [h0, Nat.cast_zero, zero_mul]))] at hsum
  simpa using h1.unique (hP.mul hsum)

/-- The form does not see a vanishing coordinate. -/
theorem blockForm_erase {k : ex} (hγ : γ k = 0) :
    blockForm a (J.erase k) γ = blockForm a J γ := by
  have h : ∀ f : ex → ℤ, ∑ l ∈ J.erase k, f l * γ l = ∑ l ∈ J, f l * γ l := fun f =>
    sum_erase J (by rw [hγ, mul_zero])
  simp only [blockForm, h]
  exact sum_erase J (by rw [hγ, zero_mul])

/-- A vector is an almost positive root of the block: the negative of a unit vector, or of square
length two without negative coordinates. -/
def IsAlmostPositive (a : ex → ex → ℕ) (J : Finset ex) (γ : ex → ℤ) : Prop :=
  (∃ t ∈ J, ∀ k ∈ J, γ k = if k = t then -1 else 0) ∨ (∀ k ∈ J, 0 ≤ γ k) ∧ blockForm a J γ = 2

/-- An almost positive root has square length two. -/
theorem IsAlmostPositive.blockForm_eq (h : IsAlmostPositive a J γ) (h0 : ∀ k ∈ J, a k k = 0) :
    blockForm a J γ = 2 := by
  obtain ⟨t, ht, htk⟩ | h := h
  · have h1 : ∀ k, ∑ l ∈ J, (a l k : ℤ) * γ l = -a t k := fun k => by
      rw [sum_eq_single_of_mem t ht fun l hl hlt => by rw [htk l hl, if_neg hlt, mul_zero],
        htk t ht, if_pos rfl, mul_neg_one]
    rw [blockForm, sum_eq_single_of_mem t ht fun l hl hlt => by rw [htk l hl, if_neg hlt, zero_mul],
      h1, htk t ht, if_pos rfl, h0 t ht]
    norm_num
  · exact h.2

/-- A vanishing coordinate is dropped from an almost positive root. -/
theorem isAlmostPositive_erase_iff {k : ex} (hk : k ∈ J) (hγ : γ k = 0) :
    IsAlmostPositive a (J.erase k) γ ↔ IsAlmostPositive a J γ := by
  refine or_congr ⟨?_, ?_⟩ (and_congr ⟨fun h l hl => ?_, fun h l hl => h l (mem_of_mem_erase hl)⟩
    (by rw [blockForm_erase hγ]))
  · rintro ⟨t, ht, h⟩
    refine ⟨t, mem_of_mem_erase ht, fun l hl => ?_⟩
    rcases eq_or_ne l k with rfl | hlk
    · rw [hγ, if_neg (ne_of_mem_erase ht).symm]
    · exact h l (mem_erase.2 ⟨hlk, hl⟩)
  · rintro ⟨t, ht, h⟩
    refine ⟨t, mem_erase.2 ⟨?_, ht⟩, fun l hl => h l (mem_of_mem_erase hl)⟩
    rintro rfl
    have := h t ht
    rw [hγ, if_pos rfl] at this
    omega
  · rcases eq_or_ne l k with rfl | hlk
    · exact hγ.ge
    · exact h l (mem_erase.2 ⟨hlk, hl⟩)

/-- A vector with positive coordinates is an almost positive root exactly when its reflection at
one part is one. -/
theorem isAlmostPositive_blockReflect_iff (hdef : IsDefiniteBlock a J)
    (hB : IsBipartiteBlock a J ε B) (hγ : ∀ k ∈ J, 0 < γ k) :
    IsAlmostPositive a J (blockReflect a J ε γ) ↔ IsAlmostPositive a J γ := by
  have h0 : ∀ k ∈ J, a k k = 0 := fun k hk => hB.eq_zero_of_sign_eq hk hk rfl
  have hform : blockForm a J (blockReflect a J ε γ) = blockForm a J γ :=
    blockForm_blockReflect hB.symm fun k hk l hl h h' => hB.eq_zero_of_sign_eq hk hl
      (h'.trans h.symm)
  refine ⟨fun h => .inr ⟨fun k hk => (hγ k hk).le, hform ▸ h.blockForm_eq h0⟩, fun h => ?_⟩
  have h2 := h.blockForm_eq h0
  by_cases hunit : ∃ t ∈ J, ε t = 1 ∧ ∀ k ∈ J, γ k = (Pi.single t 1 : ex → ℤ) k
  · obtain ⟨t, ht, hεt, htk⟩ := hunit
    obtain rfl : J = {t} := eq_singleton_iff_unique_mem.2 ⟨ht, fun k hk => by
      by_contra hkt
      have := hγ k hk
      rw [htk k hk, Pi.single_eq_of_ne hkt] at this
      exact lt_irrefl _ this⟩
    refine .inl ⟨t, ht, fun k hk => ?_⟩
    rw [mem_singleton.1 hk]
    simp [blockReflect, hεt, htk t ht, h0 t ht]
  · push Not at hunit
    exact .inr ⟨blockReflect_nonneg hdef hB hγ h2 hunit, hform.trans h2⟩

/-- The expansion of `γ` on the block `J` is a monomial in a cluster reached by mutations inside
`J`, times a Laurent monomial in the members outside `J`; it has no factor in the block exactly
for `γ = 0`, and a single one exactly for an almost positive root `γ`. -/
def HasRootExpansion (a : ex → ex → ℕ) (g : (ex → ℤ) → (ex → ℕ) → ℕ) (J : Finset ex) (γ : ex → ℤ)
    (ε : ex → ℤ) (B : Matrix (Fin m) ex ℤ) : Prop :=
  ∃ (w : List ex) (e : Fin m → ℤ), (∀ k ∈ w, k ∈ J) ∧ (∀ k ∈ J, 0 ≤ e k) ∧
    ((∀ k ∈ J, e k = 0) ↔ ∀ k ∈ J, γ k = 0) ∧
    ((∃ i ∈ J, ∀ k ∈ J, e k = if k = i then 1 else 0) ↔ IsAlmostPositive a J γ) ∧
    ∀ (F : Type) [Field F] (X : Fin m → F), IsPositiveFamily X →
      blockExpansion g J γ ε (X, B) = ∏ l, (mutateAlong w (X, B)).1 l ^ e l

/-- A coordinate that is not positive is dropped. -/
theorem HasRootExpansion.of_erase (hg : IsExpansionRule a g) (hB : IsBipartiteBlock a J ε B)
    {k : ex} (hk : k ∈ J) (hγ : γ k ≤ 0) (h : HasRootExpansion a g (J.erase k) γ ε B) :
    HasRootExpansion a g J γ ε B := by
  obtain ⟨w, e, hw, he, hzero, hroot, heq⟩ := h
  have hkw : ∀ i ∈ w, (i : Fin m) ≠ k := fun i hi e' =>
    ne_of_mem_erase (hw i hi) (Subtype.coe_injective e')
  have hek : e k = 0 := exponent_eq_zero_of_erase hg hB hk (fun j hj => ne_of_mem_erase (hw j hj))
    heq
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : Fin m → ℤ, e₁ = e + Pi.single (k : Fin m) (-γ k) := ⟨_, rfl⟩
  have hne : ∀ {l : ex}, l ≠ k → e₁ l = e l := fun {l} hl => by
    simp [he₁, Pi.single_eq_of_ne (Subtype.coe_injective.ne hl)]
  have hself : e₁ k = -γ k := by simp [he₁, hek]
  have hall : ∀ (f : ex → ℤ) (c : ex → ℤ), (∀ l ∈ J, f l = c l) ↔
      f k = c k ∧ ∀ l ∈ J.erase k, f l = c l := fun f c =>
    ⟨fun h => ⟨h k hk, fun l hl => h l (mem_of_mem_erase hl)⟩, fun h l hl => by
      rcases eq_or_ne l k with rfl | hlk
      · exact h.1
      · exact h.2 l (mem_erase.2 ⟨hlk, hl⟩)⟩
  refine ⟨w, e₁, fun i hi => mem_of_mem_erase (hw i hi), fun i hi => ?_, ?_, ?_,
    fun F _ X hX => ?_⟩
  · rcases eq_or_ne i k with rfl | hik
    · rw [hself]
      omega
    · rw [hne hik]
      exact he i (mem_erase.2 ⟨hik, hi⟩)
  · rw [hall (fun l => e₁ l) fun _ => 0, hall (fun l => γ l) fun _ => 0, hself, neg_eq_zero,
      ← hzero]
    exact and_congr_right fun _ => forall₂_congr fun l hl => by rw [hne (ne_of_mem_erase hl)]
  · rcases eq_or_ne (γ k) 0 with h0 | h0
    · rw [← isAlmostPositive_erase_iff hk h0, ← hroot]
      rw [h0, neg_zero] at hself
      constructor
      · rintro ⟨i, hi, h⟩
        refine ⟨i, mem_erase.2 ⟨?_, hi⟩, fun l hl => ?_⟩
        · rintro rfl
          have := h i hi
          rw [hself, if_pos rfl] at this
          omega
        · rw [← hne (ne_of_mem_erase hl)]
          exact h l (mem_of_mem_erase hl)
      · rintro ⟨i, hi, h⟩
        refine ⟨i, mem_of_mem_erase hi, fun l hl => ?_⟩
        rcases eq_or_ne l k with rfl | hlk
        · rw [hself, if_neg (ne_of_mem_erase hi).symm]
        · rw [hne hlk]
          exact h l (mem_erase.2 ⟨hlk, hl⟩)
    · have h1 : γ k < 0 := lt_of_le_of_ne hγ h0
      constructor
      · rintro ⟨i, hi, h⟩
        obtain rfl : i = k := by
          by_contra hik
          have := h k hk
          rw [hself, if_neg (Ne.symm hik)] at this
          omega
        refine .inl ⟨i, hi, fun l hl => ?_⟩
        rcases eq_or_ne l i with rfl | hli
        · have := h l hl
          rw [hself, if_pos rfl] at this
          rw [if_pos rfl]
          omega
        · rw [if_neg hli]
          refine hzero.1 (fun l hl => ?_) l (mem_erase.2 ⟨hli, hl⟩)
          rw [← hne (ne_of_mem_erase hl), h l (mem_of_mem_erase hl), if_neg (ne_of_mem_erase hl)]
      · rintro (⟨t, ht, h⟩ | h)
        · obtain rfl : t = k := by
            by_contra hik
            have := h k hk
            rw [if_neg (Ne.symm hik)] at this
            omega
          refine ⟨t, ht, fun l hl => ?_⟩
          rcases eq_or_ne l t with rfl | hli
          · rw [hself, h l hl, if_pos rfl, if_pos rfl, neg_neg]
          · rw [hne hli, if_neg hli]
            refine hzero.2 (fun l hl => ?_) l (mem_erase.2 ⟨hli, hl⟩)
            rw [h l (mem_of_mem_erase hl), if_neg (ne_of_mem_erase hl)]
        · exact absurd (h.1 k hk) (not_le.2 h1)
  · rw [blockExpansion_erase hk hγ, heq F X hX, he₁]
    simp only [Pi.add_apply]
    rw [prod_congr rfl fun l _ => zpow_add₀ ((hX.mutateAlong B w).ne_zero l) _ _,
      prod_mul_distrib, mul_comm]
    congr 1
    rw [prod_eq_single (k : Fin m) (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same,
      mutateAlong_fst_of_notMem _ hkw]

/-- A reflection at one part. -/
theorem HasRootExpansion.of_move (hg : IsExpansionRule a g) (hB : IsBipartiteBlock a J ε B)
    (hdef : IsDefiniteBlock a J) (hJ : J.Nonempty) (hγ : ∀ k ∈ J, 0 < γ k)
    (h : ∀ B', IsBipartiteBlock a J (-ε) B' →
      HasRootExpansion a g J (blockReflect a J ε γ) (-ε) B') :
    HasRootExpansion a g J γ ε B := by
  obtain ⟨e, he0, hblock, heq⟩ := exists_blockExpansion_move hg hB hγ
  obtain ⟨w, e', hw, he', hzero, hroot, heq'⟩ := h _ hblock
  have hadd : ∀ k ∈ J, (e + e') k = e' k := fun k hk => by rw [Pi.add_apply, he0 k hk, zero_add]
  refine ⟨(plusPart J ε).toList ++ w, e + e', fun k hk => ?_, fun k hk => ?_, ?_, ?_,
    fun F _ X hX => ?_⟩
  · rcases List.mem_append.1 hk with h | h
    · exact (mem_filter.1 (mem_toList.1 h)).1
    · exact hw k h
  · rw [hadd k hk]
    exact he' k hk
  · obtain ⟨i, hi⟩ := hJ
    refine ⟨fun h => ?_, fun h => absurd (h i hi) (hγ i hi).ne'⟩
    have h0 := hzero.1 fun k hk => (hadd k hk).symm.trans (h k hk)
    have hform : blockForm a J (blockReflect a J ε γ) = blockForm a J γ :=
      blockForm_blockReflect hB.symm fun k hk l hl h h' => hB.eq_zero_of_sign_eq hk hl
        (h'.trans h.symm)
    refine absurd (hdef γ ⟨i, hi, (hγ i hi).ne'⟩) (not_lt.2 (le_of_eq ?_))
    rw [← hform, blockForm]
    exact sum_eq_zero fun k hk => by rw [h0 k hk, zero_mul]
  · rw [← isAlmostPositive_blockReflect_iff hdef hB hγ, ← hroot]
    exact exists_congr fun i => and_congr_right fun _ => forall₂_congr fun k hk => by
      rw [hadd k hk]
  · set S := mutateAlong (plusPart J ε).toList (X, B) with hS
    have hS' : S = (S.1, matrixAlong (plusPart J ε).toList B) :=
      Prod.ext rfl (mutateAlong_snd _ _ _)
    have hpos : IsPositiveFamily S.1 := hX.mutateAlong _ _
    rw [heq F X hX, ← hS, hS', heq' F S.1 hpos, mutateAlong_append, ← hS, ← hS']
    simp only [Pi.add_apply]
    rw [prod_congr rfl fun l _ =>
      zpow_add₀ (a := (mutateAlong w S).1 l)
        (by rw [hS']; exact (hpos.mutateAlong _ w).ne_zero l) _ _, prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun l _ => ?_
    by_cases hl : l ∈ J.image (Subtype.val : ex → Fin m)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
      simp [he0 i hi]
    · rw [mutateAlong_fst_of_notMem _ (ks := w) fun i hi e' => hl (by
          rw [← e']; exact mem_image_of_mem _ (hw i hi)), hS,
        mutateAlong_fst_of_notMem _ fun i hi e' => hl (by
          rw [← e']; exact mem_image_of_mem _ (mem_filter.1 (mem_toList.1 hi)).1)]

/-- **The expansion of an almost positive root is a cluster variable**, and no other expansion is
one: on a definite block every expansion is a monomial in a reached cluster, with a single factor
exactly for the almost positive roots. -/
theorem hasRootExpansion (hg : IsExpansionRule a g) (J : Finset ex) :
    ∀ (ε : ex → ℤ) (B : Matrix (Fin m) ex ℤ) (γ : ex → ℤ), IsBipartiteBlock a J ε B →
      IsDefiniteBlock a J → HasRootExpansion a g J γ ε B := by
  induction J using Finset.strongInduction with
  | _ J ih =>
  intro ε B γ hB hdef
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨[], 0, by simp, by simp, by simp, ?_, fun F _ X _ => ?_⟩
    · simp [IsAlmostPositive, blockForm]
    · simp [blockExpansion, expansionBox, Fintype.piFinset_singleton]
      rw [show (fun _ : ex => (0 : ℕ)) = 0 from rfl, hg.zero, Nat.cast_one]
  have hstep : ∀ (ε : ex → ℤ) (B : Matrix (Fin m) ex ℤ) (γ : ex → ℤ), IsBipartiteBlock a J ε B →
      (∃ k ∈ J, γ k ≤ 0) → HasRootExpansion a g J γ ε B := by
    rintro ε B γ hB ⟨k, hk, hk0⟩
    exact .of_erase hg hB hk hk0 (ih (J.erase k) (erase_ssubset hk) ε B γ
      (hB.mono (erase_subset _ _)) (hdef.mono (erase_subset _ _)))
  obtain ⟨n, hn⟩ := exists_iterate_blockStep_nonpos (γ := γ) hne hB.sign hB.symm hB.opposite hdef
  induction n generalizing ε B γ with
  | zero => exact hstep ε B γ hB hn
  | succ n ihn =>
    by_cases h0 : ∃ k ∈ J, γ k ≤ 0
    · exact hstep ε B γ hB h0
    push Not at h0
    rw [Function.iterate_succ_apply] at hn
    exact .of_move hg hB hdef hne h0 fun B' hB' => ihn (-ε) B' _ hB' hn

end FurtherTheorems.HernandezLeclerc
