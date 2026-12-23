/-
The stretch near the crossings of the loop, above it.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Segments

/-!
# Above the crossings

Just above the `k`th crossing of the loop the stretch carries the fibre onto the part of it above
the highest new crossing, and just above the extra point it carries the second loop onto the copy
after its last crossing; the two quarters there go to quarters of those crossings.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.lift`: the stretch about a point of the loop.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.exitSet_lift`: the quarters.
-/

open Set Topology Metric

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- The stretch about the `k`th point of the loop, continued periodically about the extra one. -/
def lift (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if k = 0 then
    if p.1 < 0 then stretch n R θ (p.1 + 1, p.2)
    else ((stretch n R θ p).1 + 1, (stretch n R θ p).2)
  else stretch n R θ p

/-- The graph through the highest new crossing over the `k`th crossing. -/
def upperGraph (k : ℕ) : ℝ → ℝ :=
  if k = 0 then if n = 0 then fun _ => 0 else copyH
  else if k ≤ R then farH n R θ else copyH

/-- The crossing of the loop over whose fibre or copy the stretch puts the `k`th point. -/
def upperBase (k : ℕ) : ℕ := if k = 0 then n else k

/-- The ray by which the lifted line leaves. -/
def upperRay (k : ℕ) : ZMod 4 := if k = 0 ∧ n ≠ 0 then 0 else 1

variable {n R : ℕ} {θ : ℕ → ℝ}

namespace IsKnots

variable (h : IsKnots n R θ) {k : ℕ} (hk : k ≤ n)
include h hk

/-- The lift of the crossing. -/
theorem lift_apply :
    lift n R θ k (θ k, 0) = (θ (upperBase n k), upperGraph n R θ k (θ (upperBase n k))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · obtain ⟨e, -⟩ := h.stretch_ends (le_refl (0 : ℝ))
    rw [lift, if_pos rfl, h.zero, if_neg (lt_irrefl _), e, upperBase, if_pos rfl, upperGraph,
      if_pos rfl, h.raise_zero le_rfl, h.foot_zero, lastH]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [turned_of_le, h.zero]
    · rw [if_neg (by omega), if_neg (by omega)]
      have hl : θ n ∈ Ioo (0 : ℝ) 1 :=
        ⟨h.zero ▸ h.apply_lt hn (Nat.le_succ n), h.apply_last_lt_one⟩
      rw [(turned_eq_iff hl).2 rfl, sub_add_cancel]
  · have hne : k ≠ 0 := by omega
    rw [lift, if_neg hne, h.stretch_apply hk1 hk le_rfl, upperBase, if_neg hne, upperGraph,
      if_neg hne, h.raise_zero (h.mem_Icc (hk.trans (Nat.le_succ n))).1, h.foot_apply hk1 hk]
    split_ifs <;> rfl

/-- The lift is continuous above a neighbourhood of the crossing. -/
theorem continuousOn_lift {η : ℝ} (hη : IsGap n R θ η) :
    ContinuousOn (lift n R θ k) (Icc (θ k - η) (θ k + η) ×ˢ Icc 0 1) := by
  have hc := h.continuousOn_stretch
  have hh := hη.le_height
  have hp := hη.pos
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [h.zero, zero_sub, zero_add]
    have hR : ContinuousOn (lift n R θ 0) (Icc 0 η ×ˢ Icc (0 : ℝ) 1) := by
      have hS : ContinuousOn (stretch n R θ) (Icc 0 η ×ˢ Icc (0 : ℝ) 1) :=
        hc.mono (prod_mono (Icc_subset_Icc_right (by linarith)) subset_rfl)
      have h1 : ContinuousOn (fun p : ℝ × ℝ => ((stretch n R θ p).1 + 1, (stretch n R θ p).2))
          (Icc 0 η ×ˢ Icc (0 : ℝ) 1) :=
        ((continuous_fst.comp_continuousOn hS).add (continuousOn_const (c := (1 : ℝ)))).prodMk
          (continuous_snd.comp_continuousOn hS)
      refine h1.congr fun p hp' => ?_
      rw [lift, if_pos rfl, if_neg hp'.1.1.not_gt]
    have hL : ContinuousOn (lift n R θ 0) (Icc (-η) 0 ×ˢ Icc (0 : ℝ) 1) := by
      have hS : ContinuousOn (fun p : ℝ × ℝ => stretch n R θ (p.1 + 1, p.2))
          (Icc (-η) 0 ×ˢ Icc (0 : ℝ) 1) :=
        hc.comp (by fun_prop) fun p hp' =>
          ⟨⟨by linarith [hp'.1.1], by linarith [hp'.1.2]⟩, hp'.2⟩
      refine hS.congr fun p hp' => ?_
      rcases hp'.1.2.lt_or_eq with q | q
      · rw [lift, if_pos rfl, if_pos q]
      · obtain ⟨u, v⟩ := p
        simp only at q
        subst q
        obtain ⟨e, e'⟩ := h.stretch_ends hp'.2.1
        simp only [lift, lt_irrefl, if_false, if_true, zero_add]
        rw [e, e', sub_add_cancel]
    have := hL.union_of_isClosed hR (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    rwa [← union_prod, Icc_union_Icc_eq_Icc (by linarith) hp.le] at this
  · have hne : k ≠ 0 := by omega
    rw [show lift n R θ k = stretch n R θ from funext fun p => if_neg hne]
    have h0 := hη.two_mul_le 0 (Nat.zero_le n)
    rw [h.zero] at h0
    have h1 := hη.two_mul_le n le_rfl
    rw [h.succ_last] at h1
    exact hc.mono (prod_mono (Icc_subset_Icc
      (by linarith [h.apply_le hk1 (hk.trans (Nat.le_succ n))])
      (by linarith [h.apply_le hk (Nat.le_succ n)])) subset_rfl)

/-- **The lifted quarters.** -/
theorem exitSet_lift {η : ℝ} (hη : IsGap n R θ η) :
    ∃ δ > 0, δ ≤ η ∧ ∀ u v : ℝ, |u - θ k| < δ → 0 < v → v < δ →
      toLocal (θ (upperBase n k)) 0 (upperGraph n R θ k) (lift n R θ k (u, v)) ∈
        exitSet (upperRay n k) (θ k - u) := by
  obtain ⟨hw, m1, m2, -, -, -, m6, -⟩ := h.margins
  have hp := hη.pos
  have hh := hη.le_height
  have hgw := hη.le_width
  set g := upperGraph n R θ k with hg
  have hgc : Continuous g := by
    rw [hg]
    unfold upperGraph
    split_ifs <;> fun_prop
  set x := θ (upperBase n k) with hx
  have hloc : Continuous fun p : ℝ × ℝ => toLocal x 0 g p := by
    unfold toLocal
    fun_prop
  have hcont := hloc.continuousOn.comp (h.continuousOn_lift hk hη)
    (mapsTo_univ _ _)
  have h0 : toLocal x 0 g (lift n R θ k (θ k, 0)) = 0 := by
    rw [h.lift_apply hk]
    simp [toLocal, hg, hx]
  obtain ⟨ε, hε, hnear⟩ := Metric.continuousWithinAt_iff.1
    (hcont (θ k, 0) ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩) η hp
  have hbox : ∀ u v : ℝ, |u - θ k| < min ε η → 0 ≤ v → v < min ε η →
      |(lift n R θ k (u, v)).1 - x| < η ∧
        |(lift n R θ k (u, v)).2 - g (lift n R θ k (u, v)).1| < η := by
    intro u v hu hv0 hv
    obtain ⟨u1, u2⟩ := abs_lt.1 (hu.trans_le (min_le_right _ _))
    have := hnear (x := (u, v)) ⟨⟨by linarith, by linarith⟩, hv0,
        by linarith [min_le_right ε η]⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hv0]
      exact max_lt (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)))
    simp only [Function.comp_apply, dist_eq_norm, h0, sub_zero, Prod.norm_def,
      Real.norm_eq_abs, max_lt_iff] at this
    simpa [toLocal] using this
  refine ⟨min ε η, lt_min hε hp, min_le_right _ _, fun u v hu hv hv' => ?_⟩
  obtain ⟨bU, bV⟩ := hbox u v hu hv.le hv'
  have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv, by linarith [hv'.trans_le (min_le_right ε η)]⟩
  obtain ⟨u1, u2⟩ := abs_lt.1 (hu.trans_le (min_le_right _ _))
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · -- about the extra point
    rw [h.zero, sub_zero] at hu
    rw [h.zero, sub_zero] at u1
    rw [h.zero] at u2 ⊢
    rw [zero_sub]
    have hlast := hη.two_mul_le n le_rfl
    rw [h.succ_last] at hlast
    have hfirst := hη.two_mul_le 0 (Nat.zero_le n)
    rw [h.zero] at hfirst
    have hxn : x = θ n := by rw [hx, upperBase, if_pos rfl]
    rw [hxn] at bU
    obtain ⟨U1, U2⟩ := abs_lt.1 bU
    obtain ⟨V1, V2⟩ := abs_lt.1 bV
    set T := (lift n R θ 0 (u, v)).1 with hTd
    set Y := (lift n R θ 0 (u, v)).2 with hYd
    have hY : 0 < Y ∧ (u < 0 → T + 1 ∈ Ioo (turned Y) (1 + turned Y)) ∧
        (0 < u → T ∈ Ioo (turned Y) (1 + turned Y)) ∧
        (u = 0 → T = turned Y ∧ lastH n θ < Y) ∧
        (1 ≤ n → u < 0 → θ n < T) ∧ (1 ≤ n → 0 < u → θ n < T) := by
      rcases lt_trichotomy u 0 with q | rfl | q
      · have e : lift n R θ 0 (u, v) = stretch n R θ (u + 1, v) := by simp [lift, q]
        have hc := (h.stretch_mem le_rfl (t := u + 1)
          ⟨by linarith, by rw [h.succ_last]; linarith⟩ hv1).1
        rw [← e] at hc
        obtain ⟨hy0, a, b⟩ := h.cellImage_window le_rfl hc
        refine ⟨hy0, fun _ => ⟨a, b⟩, fun r => absurd r q.not_gt, fun r => absurd r q.ne,
          fun hn _ => ?_, fun _ r => absurd r q.not_gt⟩
        have hi := h.cellImage_interval le_rfl hc
        rw [if_neg (by omega)] at hi
        linarith [hi.1]
      · obtain ⟨e, -⟩ := h.stretch_ends hv.le
        have eq : lift n R θ 0 (0, v) =
            (turned (raise n R θ 0 v), raise n R θ 0 v) := by simp [lift, e]
        have hr := h.foot_lt_raise (t := 0) le_rfl hv
        rw [h.foot_zero] at hr
        have hY' : Y = raise n R θ 0 v := by rw [hYd, eq]
        have hT' : T = turned (raise n R θ 0 v) := by rw [hTd, eq]
        refine ⟨by rw [hY']; linarith [h.lastH_nonneg], fun r => absurd r (lt_irrefl _),
          fun r => absurd r (lt_irrefl _), fun _ => ⟨by rw [hT', hY'], by rw [hY']; exact hr⟩,
          fun _ r => absurd r (lt_irrefl _), fun _ r => absurd r (lt_irrefl _)⟩
      · have e : lift n R θ 0 (u, v) =
            ((stretch n R θ (u, v)).1 + 1, (stretch n R θ (u, v)).2) := by
          simp [lift, q.not_gt]
        have hc := (h.stretch_mem (Nat.zero_le n) (t := u)
          ⟨by rw [h.zero]; exact q, by linarith⟩ hv1).1
        have hT' : T = (stretch n R θ (u, v)).1 + 1 := by rw [hTd, e]
        have hY' : Y = (stretch n R θ (u, v)).2 := by rw [hYd, e]
        obtain ⟨hy0, a, b⟩ := h.cellImage_window (Nat.zero_le n) hc
        refine ⟨by rw [hY']; exact hy0, fun r => absurd r q.not_gt,
          fun _ => by rw [hT', hY']; exact ⟨a, b⟩, fun r => absurd r q.ne',
          fun _ r => absurd r q.not_gt, fun _ _ => ?_⟩
        have hi := h.cellImage_interval (Nat.zero_le n) hc
        rw [if_pos rfl] at hi
        linarith [hi.1]
    obtain ⟨hY0, hneg, hpos, hzero, hL, hR'⟩ := hY
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hg0 : g = fun _ => 0 := by simp [hg, upperGraph]
      rw [show upperRay 0 0 = 1 by simp [upperRay], hxn, h.zero]
      rw [hg0, sub_zero] at V1 V2
      have hρ : turned Y = 0 := turned_of_le (by linarith)
      rw [h.zero] at U1 U2
      rw [hg0]
      refine SameSign.mem_exitSet_one (by simpa [← hYd] using hY0) ?_
      simp only [Int.cast_zero, sub_zero, neg_neg, ← hTd]
      refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
      · linarith [(hpos q).1]
      · linarith [(hneg q).2]
      · rw [(hzero q).1, hρ]
    · have hn0 : n ≠ 0 := by omega
      have hg0 : g = copyH := by simp [hg, upperGraph, hn0]
      have hT0 : θ n < T := by
        rcases lt_trichotomy u 0 with q | q | q
        · exact hL hn q
        · obtain ⟨e, e'⟩ := hzero q
          rw [e]
          exact h.lt_turned_of_lastH hn e'
        · exact hR' hn q
      have hθn : 0 < θ n := h.zero ▸ h.apply_lt hn (Nat.le_succ n)
      have hT1 : T ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [show upperRay n 0 = 0 by simp [upperRay, hn0], hxn, hg0]
      refine SameSign.mem_exitSet_zero (by simp [← hTd]; linarith) ?_
      simp only [Int.cast_zero, sub_zero, ← hTd, ← hYd]
      refine ⟨fun q => sub_pos.2 ((lt_turned_iff ⟨hT1.1.le, hT1.2⟩).1 ?_),
        fun q => sub_neg.2 ?_, fun q => sub_eq_zero.2 ((turned_eq_iff hT1).1 ?_)⟩
      · linarith [(hneg (neg_pos.1 q)).2]
      · have := (hpos (neg_lt_zero.1 q)).1
        by_contra! hc
        rcases hc.lt_or_eq with r | r
        · linarith [(lt_turned_iff ⟨hT1.1.le, hT1.2⟩).2 r]
        · linarith [(turned_eq_iff hT1).2 r.symm]
      · exact (hzero (neg_eq_zero.1 q)).1.symm
  · -- above a crossing
    have hne : k ≠ 0 := by omega
    have hxk : x = θ k := by rw [hx, upperBase, if_neg hne]
    have hlift : ∀ p, lift n R θ k p = stretch n R θ p := fun p => if_neg hne
    rw [show upperRay n k = 1 by simp [upperRay, hne], hxk]
    have hθ0 := h.mem_Icc (hk.trans (Nat.le_succ n))
    have hat : ∀ v' : ℝ, 0 < v' → 0 < (stretch n R θ (θ k, v')).2 -
        g (stretch n R θ (θ k, v')).1 := fun v' hv'0 => by
      have e : g (θ k) = foot n R θ (θ k) := by
        rw [hg, upperGraph, if_neg hne, h.foot_apply hk1 hk]
        split_ifs <;> rfl
      rw [h.stretch_apply hk1 hk hv'0.le]
      simp only
      rw [e]
      linarith [h.foot_lt_raise hθ0.1 hv'0]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hside : ∀ u' : ℝ, |u' - θ (j + 1)| < min ε η → u' ≠ θ (j + 1) →
        ∃ i ≤ n, u' ∈ Ioo (θ i) (θ (i + 1)) ∧ (i = j ∧ u' < θ (j + 1) ∨
          i = j + 1 ∧ θ (j + 1) < u') := fun u' hu' hne' => by
      obtain ⟨a1, a2⟩ := abs_lt.1 (hu'.trans_le (min_le_right _ _))
      rcases lt_or_gt_of_ne hne' with q | q
      · exact ⟨j, by omega, ⟨by linarith [hη.two_mul_le j (by omega)], q⟩, .inl ⟨rfl, q⟩⟩
      · exact ⟨j + 1, hk, ⟨q, by linarith [hη.two_mul_le (j + 1) hk]⟩, .inr ⟨rfl, q⟩⟩
    have hfree : ∀ u', |u' - θ (j + 1)| < min ε η → u' ≠ θ (j + 1) →
        stretch n R θ (u', v) ∉ lowerCurves n R θ := by
      intro u' hu' hne' hl
      obtain ⟨i, hi, hmem, -⟩ := hside u' hu' hne'
      have := h.cellImage_free hi (h.stretch_mem hi hmem hv1).1
      exact this.1 (by simpa using IsKnots.add_int_mem_lowerCurves 1 (t :=
        (stretch n R θ (u', v)).1) (y := (stretch n R θ (u', v)).2) hl)
    have hV : 0 < (stretch n R θ (u, v)).2 - g (stretch n R θ (u, v)).1 := by
      by_contra! hc
      set seg : ℝ → ℝ := fun σ => (1 - σ) * u + σ * θ (j + 1)
      have hseg : ∀ σ ∈ Icc (0 : ℝ) 1, |seg σ - θ (j + 1)| < min ε η := fun σ hσ => by
        rw [show seg σ - θ (j + 1) = (1 - σ) * (u - θ (j + 1)) by simp only [seg]; ring, abs_mul,
          abs_of_nonneg (by linarith [hσ.2] : 0 ≤ 1 - σ)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hσ.1])).trans_lt hu
      have hcs : ContinuousOn (fun σ => toLocal (θ (j + 1)) 0 g (stretch n R θ (seg σ, v)))
          (Icc 0 1) := by
        rw [hxk] at hcont
        have hcont' : ContinuousOn (fun p => toLocal (θ (j + 1)) 0 g (stretch n R θ p))
            (Icc (θ (j + 1) - η) (θ (j + 1) + η) ×ˢ Icc 0 1) :=
          hcont.congr fun p _ => by simp [hlift]
        refine hcont'.comp
          (Continuous.continuousOn (by simp only [seg]; fun_prop)) fun σ hσ => ?_
        obtain ⟨a1, a2⟩ := abs_lt.1 ((hseg σ hσ).trans_le (min_le_right _ _))
        exact ⟨⟨by linarith, by linarith⟩, hv1.1.le, hv1.2.le⟩
      have hend : 0 ≤ (toLocal (θ (j + 1)) 0 g (stretch n R θ (seg 1, v))).2 := by
        simpa [seg, toLocal] using (hat v hv).le
      obtain ⟨σ, hσ, e⟩ := intermediate_value_Icc zero_le_one
        (continuous_snd.comp_continuousOn hcs)
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa [seg, toLocal] using hc, hend⟩)
      simp only [Function.comp_apply, toLocal, Int.cast_zero, sub_zero] at e
      by_cases hσ' : seg σ = θ (j + 1)
      · rw [hσ'] at e
        linarith [hat v hv]
      · refine hfree _ (hseg σ hσ) hσ' ?_
        obtain ⟨c1, c2⟩ := hbox (seg σ) v (hseg σ hσ) hv.le hv'
        rw [hlift, hxk] at c1
        obtain ⟨d1, d2⟩ := abs_lt.1 c1
        set P := stretch n R θ (seg σ, v)
        have hT : P.1 ∈ Ioo (θ (j + 1) - η) (θ (j + 1) + η) := ⟨by linarith, by linarith⟩
        have hP : P = (P.1, g P.1) := Prod.ext rfl (by linarith)
        rw [hP, hg, upperGraph, if_neg hne]
        have h00 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hp⟩
        split_ifs with hR
        · simpa using (hη.far_sides h hk1 hR hT h00).1.2 rfl
        · simpa using (hη.copy_sides h hk1 hk hT h00).1.2 rfl
    refine SameSign.mem_exitSet_one (by simpa [hlift] using hV) ?_
    simp only [hlift, Int.cast_zero, sub_zero, neg_sub]
    have hiv : ∀ u', |u' - θ (j + 1)| < min ε η → u' ≠ θ (j + 1) →
        (u' < θ (j + 1) → (stretch n R θ (u', v)).1 < θ (j + 1)) ∧
          (θ (j + 1) < u' → θ (j + 1) < (stretch n R θ (u', v)).1) := by
      intro u' hu' hne'
      obtain ⟨i, hi, hmem, hcase⟩ := hside u' hu' hne'
      have hint := h.cellImage_interval hi (h.stretch_mem hi hmem hv1).1
      rcases hcase with ⟨rfl, q⟩ | ⟨rfl, q⟩
      · refine ⟨fun _ => ?_, fun r => absurd q r.not_gt⟩
        split_ifs at hint with r
        · subst r
          linarith [hint.2]
        · linarith [hint.2]
      · refine ⟨fun r => absurd q r.not_gt, fun _ => ?_⟩
        rw [if_neg (by omega)] at hint
        linarith [hint.1]
    refine ⟨fun q => sub_pos.2 ((hiv u hu (by linarith)).2 (by linarith)),
      fun q => sub_neg.2 ((hiv u hu (by linarith)).1 (by linarith)), fun q => ?_⟩
    rw [show u = θ (j + 1) by linarith, h.stretch_apply hk1 hk hv.le]
    simp

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
