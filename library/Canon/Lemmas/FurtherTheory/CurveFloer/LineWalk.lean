/-
The crossings of a transverse line with the axis between two of them form a walk.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneOfImmersion
import Canon.Lemmas.BorderedFloer.CurveFloer.SimpleZeros
import Canon.Lemmas.FurtherTheory.CurveFloer.LuneBigon
import Mathlib.Order.Interval.Set.Nat

/-!
# The walk between two crossings

Between two times at which a line crosses the axis transversely there are finitely many such times,
and at each of them the line changes its side.  Numbered from the first time to the second they
form a walk, and a numbering in order is unique.

## Main results

* `FurtherTheory.CurveFloer.exists_isCrossingWalk`: the walk between two crossings.
* `FurtherTheory.CurveFloer.eqOn_of_image_eq`: there is one numbering in each order.
-/

open Complex Set Filter
open BorderedFloer.CurveFloer

noncomputable section

namespace FurtherTheory.CurveFloer

/-- Two numberings of one set in increasing order agree. -/
theorem eqOn_of_image_eq {m n : ℕ} {s t : ℕ → ℝ} (hs : StrictMonoOn s (Iic m))
    (ht : StrictMonoOn t (Iic n)) (h : s '' Iic m = t '' Iic n) : m = n ∧ EqOn s t (Iic m) := by
  have hmn : m = n := by
    have := congrArg ncard h
    rw [hs.injOn.ncard_image, ht.injOn.ncard_image, ncard_Iic_nat, ncard_Iic_nat] at this
    omega
  subst hmn
  refine ⟨rfl, fun k hk => congrFun ((StrictMono.range_inj (f := fun i : Iic m => s i)
    (g := fun i : Iic m => t i) (fun a b hab => hs a.2 b.2 hab) fun a b hab => ht a.2 b.2 hab).1 ?_)
    ⟨k, hk⟩⟩
  rw [range_comp' s, range_comp' t, Subtype.range_coe, h]

/-- Two numberings of one set in order, with one first and one last element, agree. -/
theorem eqOn_of_monotone {m n : ℕ} {s t : ℕ → ℝ}
    (hs : StrictMonoOn s (Iic m) ∨ StrictAntiOn s (Iic m))
    (ht : StrictMonoOn t (Iic n) ∨ StrictAntiOn t (Iic n)) (h₀ : s 0 = t 0) (h₁ : s m = t n)
    (h : s '' Iic m = t '' Iic n) (hm : 0 < m) : m = n ∧ EqOn s t (Iic m) := by
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact eqOn_of_image_eq hs ht h
  · exfalso
    linarith [hs (Nat.zero_le m : 0 ∈ Iic m) (le_refl m : m ∈ Iic m) hm,
      ht.antitoneOn (Nat.zero_le n : 0 ∈ Iic n) (le_refl n : n ∈ Iic n) (Nat.zero_le n)]
  · exfalso
    linarith [hs (Nat.zero_le m : 0 ∈ Iic m) (le_refl m : m ∈ Iic m) hm,
      ht.monotoneOn (Nat.zero_le n : 0 ∈ Iic n) (le_refl n : n ∈ Iic n) (Nat.zero_le n)]
  · obtain ⟨e, he⟩ := eqOn_of_image_eq (s := fun k => -s k) (t := fun k => -t k) hs.neg ht.neg
      (by rw [← image_image Neg.neg s, ← image_image Neg.neg t, h])
    exact ⟨e, fun k hk => neg_injective (he hk)⟩

/-- Between two crossings of a transverse line with the axis there are finitely many, and they
form a walk from the first to the second. -/
theorem exists_isCrossingWalk {l : ℝ → ℝ × ℝ} (hl : Differentiable ℝ l)
    (htr : ∀ t, (l t).2 = 0 → (deriv l t).2 ≠ 0) {a b : ℝ} (hab : a ≠ b) (ha : (l a).2 = 0)
    (hb : (l b).2 = 0) :
    ∃ (m : ℕ) (T : ℕ → ℝ) (side : ℕ → Bool), 0 < m ∧ T 0 = a ∧ T m = b ∧
      T '' Iic m = {τ | τ ∈ uIcc a b ∧ (l τ).2 = 0} ∧
      IsCrossingWalk (fun t => equivRealProdCLM.symm (l t)) T side 0 m := by
  set h : ℝ → ℝ := fun τ => (l τ).2
  have hd : ∀ τ, HasDerivAt h (deriv l τ).2 τ := fun τ =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hl τ).hasDerivAt
  have hc : Continuous h := continuous_snd.comp hl.continuous
  -- finitely many zeros
  set Z : Set ℝ := {τ | τ ∈ uIcc a b ∧ h τ = 0}
  have hZ : Z.Finite := by
    refine (isCompact_uIcc.inter_right (isClosed_eq hc continuous_const)).finite ?_
    refine isDiscrete_iff_nhdsNE.2 fun τ hτ => inf_principal_eq_bot.2 ?_
    filter_upwards [eventually_pos_of_simple_zero (hd τ) hτ.2 (htr τ hτ.2)] with σ hσ hmem
    exact hσ.ne' (by rw [show h σ = 0 from hmem.2, mul_zero, mul_zero])
  obtain ⟨m, u, hm, hu₀, hum, hmono, himg⟩ := exists_enumeration hZ
    (a := min a b) (b := max a b)
    ⟨⟨left_mem_Icc.2 min_le_max, by rcases min_choice a b with e | e <;> simp [e, h, ha, hb]⟩,
      fun x hx => hx.1.1⟩
    ⟨⟨right_mem_Icc.2 min_le_max, by rcases max_choice a b with e | e <;> simp [e, h, ha, hb]⟩,
      fun x hx => hx.1.2⟩ (min_lt_max.2 hab)
  obtain ⟨T, hT₀, hTm, hT, hTimg⟩ : ∃ T : ℕ → ℝ, T 0 = a ∧ T m = b ∧
      (StrictMonoOn T (Icc 0 m) ∨ StrictAntiOn T (Icc 0 m)) ∧ T '' Iic m = Z := by
    rcases hab.lt_or_gt with e | e
    · rw [min_eq_left e.le] at hu₀
      rw [max_eq_right e.le] at hum
      exact ⟨u, hu₀, hum, .inl (hmono.mono fun k hk => hk.2), himg⟩
    · rw [min_eq_right e.le] at hu₀
      rw [max_eq_left e.le] at hum
      refine ⟨fun k => u (m - k), by simpa using hum, by simpa using hu₀,
        .inr fun p hp q hq hpq => hmono (Nat.sub_le m q) (Nat.sub_le m p) (by
          have := hq.2; omega), ?_⟩
      rw [← himg]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨k, -, rfl⟩
        exact ⟨m - k, Nat.sub_le m k, rfl⟩
      · rintro _ ⟨k, hk, rfl⟩
        exact ⟨m - k, Nat.sub_le m k, by simp only [Nat.sub_sub_self (show k ≤ m from hk)]⟩
  have hzero : ∀ k ≤ m, h (T k) = 0 := fun k hk => (hTimg.subset (mem_image_of_mem T hk)).2
  have hTI : ∀ k ≤ m, T k ∈ uIcc a b := fun k hk => (hTimg.subset (mem_image_of_mem T hk)).1
  -- no zero and one sign on each step
  have hno : ∀ k < m, ∀ τ ∈ uIoo (T k) (T (k + 1)), h τ ≠ 0 := fun k hk τ hτ h0 => by
    obtain ⟨j, hj : j ≤ m, rfl⟩ := hTimg.superset
      ⟨uIcc_subset_uIcc (hTI k hk.le) (hTI _ hk) (uIoo_subset_uIcc_self hτ), h0⟩
    have hk₀ : k ∈ Icc 0 m := ⟨Nat.zero_le k, hk.le⟩
    have hk₁ : k + 1 ∈ Icc 0 m := ⟨Nat.zero_le _, hk⟩
    have hj' : j ∈ Icc 0 m := ⟨Nat.zero_le j, hj⟩
    rcases hT with hT | hT
    · rw [uIoo_of_lt (hT hk₀ hk₁ k.lt_succ_self)] at hτ
      have := (hT.lt_iff_lt hk₀ hj').1 hτ.1
      have := (hT.lt_iff_lt hj' hk₁).1 hτ.2
      omega
    · rw [uIoo_of_gt (hT hk₀ hk₁ k.lt_succ_self)] at hτ
      have := (hT.lt_iff_gt hk₁ hj').1 hτ.1
      have := (hT.lt_iff_gt hj' hk₀).1 hτ.2
      omega
  set B : ℕ → Bool := fun k => decide (0 < h ((T k + T (k + 1)) / 2))
  have hsign : ∀ k < m, ∀ τ ∈ uIoo (T k) (T (k + 1)), if B k then 0 < h τ else h τ < 0 := by
    intro k hk τ hτ
    have hne : T k ≠ T (k + 1) := fun e => by simp [e] at hτ
    have hmid : (T k + T (k + 1)) / 2 ∈ uIoo (T k) (T (k + 1)) := by
      rcases hne.lt_or_gt with e | e
      · rw [uIoo_of_lt e]; constructor <;> linarith
      · rw [uIoo_of_gt e]; constructor <;> linarith
    have hI : IsPreconnected (uIoo (T k) (T (k + 1))) := isPreconnected_Ioo
    have h0 := hno k hk τ hτ
    have h1 := hno k hk _ hmid
    simp only [B, decide_eq_true_eq]
    split_ifs with hpos
    · by_contra hle
      obtain ⟨σ, hσ, hσ0⟩ := hI.intermediate_value hτ hmid hc.continuousOn
        ⟨not_lt.1 hle, hpos.le⟩
      exact hno k hk σ hσ hσ0
    · by_contra hle
      obtain ⟨σ, hσ, hσ0⟩ := hI.intermediate_value hmid hτ hc.continuousOn
        ⟨not_lt.1 hpos, not_lt.1 hle⟩
      exact hno k hk σ hσ hσ0
  -- the sides alternate
  have halt : ∀ k, k + 1 < m → B (k + 1) = !B k := fun k hk => by
    have hz := eventually_pos_of_simple_zero (hd (T (k + 1))) (hzero _ hk.le)
      (htr _ (hzero _ hk.le))
    set c := T (k + 1)
    set d := (deriv l c).2
    have m₀ : k ∈ Icc 0 m := ⟨Nat.zero_le k, by omega⟩
    have m₁ : k + 1 ∈ Icc 0 m := ⟨Nat.zero_le _, hk.le⟩
    have m₂ : k + 2 ∈ Icc 0 m := ⟨Nat.zero_le _, hk⟩
    obtain ⟨p, hp, hps⟩ : ∃ p, p ∈ uIoo (T k) c ∧ 0 < d * ((p - c) * h p) := by
      rcases hT with hT | hT
      · have e := hT m₀ m₁ k.lt_succ_self
        rw [uIoo_of_lt e]
        exact (Filter.Eventually.and (Ioo_mem_nhdsLT e)
          (hz.filter_mono (nhdsWithin_mono c fun x hx => (ne_of_lt hx : x ≠ c)))).exists
      · have e := hT m₀ m₁ k.lt_succ_self
        rw [uIoo_of_gt e]
        exact (Filter.Eventually.and (Ioo_mem_nhdsGT e)
          (hz.filter_mono (nhdsWithin_mono c fun x hx => (ne_of_gt hx : x ≠ c)))).exists
    obtain ⟨q, hq, hqs⟩ : ∃ q, q ∈ uIoo c (T (k + 2)) ∧ 0 < d * ((q - c) * h q) := by
      rcases hT with hT | hT
      · have e := hT m₁ m₂ (k + 1).lt_succ_self
        rw [uIoo_of_lt e]
        exact (Filter.Eventually.and (Ioo_mem_nhdsGT e)
          (hz.filter_mono (nhdsWithin_mono c fun x hx => (ne_of_gt hx : x ≠ c)))).exists
      · have e := hT m₁ m₂ (k + 1).lt_succ_self
        rw [uIoo_of_gt e]
        exact (Filter.Eventually.and (Ioo_mem_nhdsLT e)
          (hz.filter_mono (nhdsWithin_mono c fun x hx => (ne_of_lt hx : x ≠ c)))).exists
    have hopp : (p - c) * (q - c) < 0 := by
      rcases hT with hT | hT
      · have e₀ := hT m₀ m₁ k.lt_succ_self
        have e₁ := hT m₁ m₂ (k + 1).lt_succ_self
        rw [uIoo_of_lt e₀] at hp
        rw [uIoo_of_lt e₁] at hq
        exact mul_neg_of_neg_of_pos (by linarith [hp.2]) (by linarith [hq.1])
      · have e₀ := hT m₀ m₁ k.lt_succ_self
        have e₁ := hT m₁ m₂ (k + 1).lt_succ_self
        rw [uIoo_of_gt e₀] at hp
        rw [uIoo_of_gt e₁] at hq
        exact mul_neg_of_pos_of_neg (by linarith [hp.1]) (by linarith [hq.2])
    have hprod : h p * h q < 0 := by
      by_contra hle
      nlinarith [mul_pos hps hqs, mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_self_nonneg d) (not_lt.1 hle)) hopp.le]
    have sp := hsign k (by omega) p hp
    have sq := hsign (k + 1) hk q hq
    cases e₀ : B k <;> cases e₁ : B (k + 1) <;> simp [e₀, e₁] at sp sq ⊢ <;> nlinarith
  have hside : ∀ k < m, sideAt (B 0) k = B k := fun k => by
    induction k with
    | zero => simp [sideAt]
    | succ k ih => exact fun hk => by rw [sideAt_succ, ih (by omega), halt k hk]
  refine ⟨m, T, sideAt (B 0), hm, hT₀, hTm, hTimg, fun k hk => ?_, hT, fun k _ hk τ hτ => ?_,
    fun k _ _ => sideAt_succ _ k⟩
  · simpa [h] using hzero k hk.2
  · simpa [h, hside k hk] using hsign k hk τ hτ

end FurtherTheory.CurveFloer
