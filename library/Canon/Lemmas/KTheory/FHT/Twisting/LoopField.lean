/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AffineAction
import Canon.Lemmas.KTheory.LoopMonodromy

/-!
# Monodromy from a field of splitting classes

A field of splitting classes along a path on the unit interval is that of a splitting along the
path: the continuous families near finitely many points are joined by constant unitary
operators, as their classes agree where they meet.  A loop along which such a field moves by a
weight has that weight as monodromy.

## Main results

* `KTheory.CompactOperatorBundle.IsSplittingField.nonempty_loopSplitting`: splittings along the
  path exist.
* `KTheory.CompactOperatorBundle.IsSplittingField.hasLoopMonodromy`: the monodromy of a loop.
-/

open Filter LieStrata Set
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G} {c : ℝ → X}
  {Λ : ℝ → τ.SplittingClass a}

omit [Fintype ι] in
/-- A continuous family moved by one unitary operator is continuous. -/
theorem IsContinuousFamily.move {W : Type*} [TopologicalSpace W] {S : W → τ.TorusSplitting a}
    (hS : IsContinuousFamily S) (w : unitary (H →L[ℂ] H)) :
    IsContinuousFamily fun x => (S x).move w where
  continuous_frame := τ.continuous_act.comp (hS.continuous_frame.prodMk continuous_const)
  continuous_rep v :=
    show Continuous fun q : W × (ι → ℝ) => ((w⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
      (((S q.1).rep q.2 : H →L[ℂ] H) ((w : H →L[ℂ] H) v)) from
    (ContinuousLinearMap.continuous _).comp (hS.continuous_rep _)

omit [Fintype ι] in
/-- A map that agrees on a subset of the line with a continuous family is continuous there. -/
theorem IsContinuousFamily.continuousOn {N : Set ℝ} {S : N → τ.TorusSplitting a}
    (hS : IsContinuousFamily S) {S' : ℝ → τ.TorusSplitting a} (h : ∀ x : N, S' x = S x) :
    ContinuousOn (fun t => (S' t).frame) N ∧
      ∀ v, ContinuousOn (fun q : ℝ × (ι → ℝ) => ((S' q.1).rep q.2 : H →L[ℂ] H) v)
        (N ×ˢ univ) := by
  refine ⟨continuousOn_iff_continuous_domRestrict.2 (hS.continuous_frame.congr fun x => ?_),
    fun v => continuousOn_iff_continuous_domRestrict.2
      (((hS.continuous_rep v).comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
        fun q : (N ×ˢ univ : Set (ℝ × (ι → ℝ))) => q.2.1).prodMk
          (continuous_snd.comp continuous_subtype_val))).congr fun q => ?_)⟩
  · simp only [Set.domRestrict_apply, h]
  · simp only [Set.domRestrict_apply, Function.comp_apply, ← h]

omit [Fintype ι] in
/-- **A field along a path is that of a continuous family on the whole interval.** -/
theorem IsSplittingField.exists_continuousOn (h : IsSplittingField c (Icc 0 1) Λ) :
    ∃ S : ℝ → τ.TorusSplitting a, ContinuousOn (fun t => (S t).frame) (Icc 0 1) ∧
      (∀ v, ContinuousOn (fun q : ℝ × (ι → ℝ) => ((S q.1).rep q.2 : H →L[ℂ] H) v)
        (Icc 0 1 ×ˢ univ)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (S t).toClass = Λ t := by
  classical
  obtain ⟨S₀, hS₀⟩ := (Λ 0).exists_toClass_eq
  choose N S hN hS hSe using h.exists_family
  have hball : ∀ z : Icc (0 : ℝ) 1, ∃ ε > 0, Metric.ball z.1 ε ∩ Icc 0 1 ⊆ N z z.2 := fun z =>
    Metric.mem_nhdsWithin_iff.1 (hN z z.2)
  choose ε hε hεN using hball
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun z : Icc (0 : ℝ) 1 => Metric.ball z.1 (ε z)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hε _)⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  suffices H : ∀ k : ℕ, k ≤ n + 1 → ∃ T : ℝ → τ.TorusSplitting a,
      ContinuousOn (fun t => (T t).frame) (Icc 0 ((k : ℝ) / (n + 1))) ∧
      (∀ v, ContinuousOn (fun q : ℝ × (ι → ℝ) => ((T q.1).rep q.2 : H →L[ℂ] H) v)
        (Icc 0 ((k : ℝ) / (n + 1)) ×ˢ univ)) ∧
      ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) / (n + 1)), (T t).toClass = Λ t by
    simpa [Nat.cast_add, Nat.cast_one, div_self (n.cast_add_one_ne_zero : (n : ℝ) + 1 ≠ 0)]
      using H (n + 1) le_rfl
  have hn0 : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ => S₀, continuousOn_const,
      fun v => ((S₀.continuous_rep v).comp continuous_snd).continuousOn, fun t ht => ?_⟩
    simp only [CharP.cast_eq_zero, zero_div, Icc_self, mem_singleton_iff] at ht
    rw [ht, hS₀]
  | succ k ih =>
    obtain ⟨T, hTf, hTr, hTe⟩ := ih (Nat.le_of_succ_le hk)
    set r : ℝ := (k : ℝ) / (n + 1)
    set r' : ℝ := ((k + 1 : ℕ) : ℝ) / (n + 1)
    have hr0 : 0 ≤ r := by positivity
    have hrr : r' = r + 1 / (n + 1) := by simp [r, r', add_div]
    have hr'1 : r' ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hk)
    have hle : r ≤ r' := by rw [hrr]; exact le_add_of_nonneg_right (by positivity)
    have hr : r ∈ Icc (0 : ℝ) 1 := ⟨hr0, hle.trans hr'1⟩
    obtain ⟨z, hz⟩ := hcov r hr
    have hsub : Icc r r' ⊆ N z z.2 := fun t ht => hεN z ⟨hz (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      linarith [ht.2]), hr0.trans ht.1, ht.2.trans hr'1⟩
    have hrN : r ∈ N z z.2 := hsub ⟨le_rfl, hle⟩
    obtain ⟨w, hw⟩ := TorusSplitting.toClass_eq_iff.1
      ((hSe z z.2 ⟨r, hrN⟩).trans (hTe r ⟨hr0, le_rfl⟩).symm)
    let R : ℝ → τ.TorusSplitting a := fun t =>
      if ht : t ∈ N z z.2 then (S z z.2 ⟨t, ht⟩).move w else S₀
    obtain ⟨hRf, hRr⟩ := ((hS z z.2).move w).continuousOn (S' := R) fun x => dif_pos x.2
    have hRe : ∀ t ∈ Icc r r', (R t).toClass = Λ t := fun t ht => by
      rw [show R t = (S z z.2 ⟨t, hsub ht⟩).move w from dif_pos (hsub ht),
        ← (TorusSplitting.toClass_eq_iff.2 ⟨w, rfl⟩), hSe]
    let T' : ℝ → τ.TorusSplitting a := fun t => if t ≤ r then T t else R t
    have hT₁ : ∀ t ∈ Icc 0 r, T' t = T t := fun t ht => if_pos ht.2
    have hT₂ : ∀ t ∈ Icc r r', T' t = R t := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · subst h
        rw [hT₁ _ ⟨hr0, le_rfl⟩, show R r = (S z z.2 ⟨r, hrN⟩).move w from dif_pos hrN, hw]
      · exact if_neg h.not_ge
    refine ⟨T', ?_, fun v => ?_, fun t ht => ?_⟩
    · rw [← Icc_union_Icc_eq_Icc hr0 hle]
      exact (hTf.congr fun t ht => congrArg TorusSplitting.frame (hT₁ t ht)).union_of_isClosed
        ((hRf.mono hsub).congr fun t ht => congrArg TorusSplitting.frame (hT₂ t ht))
        isClosed_Icc isClosed_Icc
    · rw [← Icc_union_Icc_eq_Icc hr0 hle, Set.union_prod]
      exact ((hTr v).congr fun q hq => by rw [hT₁ _ hq.1]).union_of_isClosed
        (((hRr v).mono (prod_mono hsub subset_rfl)).congr fun q hq => by rw [hT₂ _ hq.1])
        (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
    · rcases le_total t r with htr | htr
      · rw [hT₁ t ⟨ht.1, htr⟩, hTe t ⟨ht.1, htr⟩]
      · rw [hT₂ t ⟨htr, ht.2⟩, hRe t ⟨htr, ht.2⟩]

omit [Fintype ι] in
/-- **A field along a path gives a splitting along it.** -/
theorem IsSplittingField.nonempty_loopSplitting (h : IsSplittingField c (Icc 0 1) Λ) :
    Nonempty (LoopSplitting τ a c) := by
  obtain ⟨S, hf, hr, he⟩ := h.exists_continuousOn
  exact ⟨{
    frame := fun t => (S t).frame
    continuous_frame := hf
    proj_frame := fun t ht => by
      have hp := h.point_eq t ht
      rwa [← he t ht, SplittingClass.point_toClass] at hp
    rep := fun t => (S t).rep
    continuous_rep := hr
    rep_add := fun t _ => (S t).rep_add
    rep_int := fun t _ => (S t).rep_int
    smul_frame := fun t _ => (S t).smul_frame }⟩

/-- **A loop along which a field moves by a weight has that monodromy.** -/
theorem IsSplittingField.hasLoopMonodromy (h : IsSplittingField c (Icc 0 1) Λ)
    (hloop : c 1 = c 0) {ℓ : ι → ℤ} (hl : Λ 1 = (Λ 0).shift (-ℓ)) :
    HasLoopMonodromy τ a c fun i => (ℓ i : ℝ) := by
  refine ⟨hloop, h.nonempty_loopSplitting, fun S w hw y => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let T : Icc (0 : ℝ) 1 → τ.TorusSplitting a := fun t =>
    { frame := S.frame t
      rep := S.rep t
      continuous_rep := fun v => (S.continuous_rep v).comp_continuous
        (continuous_const.prodMk continuous_id) fun y => ⟨t.2, trivial⟩
      rep_add := S.rep_add t t.2
      rep_int := S.rep_int t t.2
      smul_frame := S.smul_frame t t.2 }
  have hT : IsContinuousFamily T :=
    ⟨S.continuous_frame.comp_continuous continuous_subtype_val fun t => t.2,
      fun v => (S.continuous_rep v).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun q => ⟨q.1.2, trivial⟩⟩
  let L : ℝ → τ.SplittingClass a := fun t => (T (projIcc 0 1 zero_le_one t)).toClass
  have hL : ∀ t : Icc (0 : ℝ) 1, L t = (T t).toClass := fun t => by
    simp only [L, projIcc_val]
  have hfield : IsSplittingField c (Icc 0 1) L :=
    ⟨fun t ht => by
      rw [show L t = (T ⟨t, ht⟩).toClass from hL ⟨t, ht⟩, SplittingClass.point_toClass]
      exact S.proj_frame t ht,
    fun _ _ => ⟨Icc 0 1, T, self_mem_nhdsWithin, hT, fun x => (hL x).symm⟩⟩
  obtain ⟨μ, hμ⟩ := h.exists_shift_eq isPreconnected_Icc hfield
  have hcls : ((T ⟨0, h0⟩).shift (-ℓ)).toClass = (T ⟨1, h1⟩).toClass := by
    rw [← SplittingClass.shift_toClass, ← hL, ← hL, ← hμ 0 h0, ← hμ 1 h1, hl,
      SplittingClass.shift_shift, SplittingClass.shift_shift, add_comm]
  obtain ⟨u, hu⟩ := TorusSplitting.toClass_eq_iff.1 hcls
  have hframe : S.frame 1 = τ.act (S.frame 0) u := congrArg TorusSplitting.frame hu
  obtain ⟨z, hz⟩ := (τ.act_eq_self_iff (S.frame 0) (u * w⁻¹)).1 (by
    rw [← τ.act_mul, ← hframe, hw, τ.act_mul, mul_inv_cancel, τ.act_one])
  have huw : (u : H →L[ℂ] H) = z • (w : H →L[ℂ] H) := by
    rw [show u = u * w⁻¹ * w from (inv_mul_cancel_right u w).symm, Submonoid.coe_mul, hz,
      smul_mul_assoc, one_mul]
  have hz0 : z ≠ 0 := fun h => coe_unitary_ne_zero u (by rw [huw, h, zero_smul])
  have hrep : u * S.rep 1 y = weightUnitary (-ℓ) y * S.rep 0 y * u := by
    rw [show S.rep 1 y = u⁻¹ * (weightUnitary (-ℓ) y * S.rep 0 y) * u from
      congrFun (congrArg TorusSplitting.rep hu) y]
    group
  have hexp : (Circle.exp (2 * Real.pi * ∑ i, (ℓ i : ℝ) * y i) : ℂ) = (weightExp ℓ y : ℂ) := by
    simp [weightExp, weightForm_apply, mul_comm]
  refine smul_right_injective (H →L[ℂ] H) hz0 ?_
  have hc := congrArg Subtype.val hrep
  simp only [Submonoid.coe_mul, coe_weightUnitary, neg_neg, huw, smul_mul_assoc, one_mul,
    mul_smul_comm] at hc
  dsimp only
  rw [hc, hexp, smul_comm]

end KTheory.CompactOperatorBundle
