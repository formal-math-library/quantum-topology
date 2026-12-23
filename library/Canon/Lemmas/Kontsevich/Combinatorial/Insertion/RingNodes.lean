/-
The nodes of a small ring round a descending strand, and the windows between them.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingLevels

/-!
# The nodes of a ring round a descending strand

The ring has its maximum at the parameter `-b` of the strand, crosses it in the projection at
`-q` and `q`, and has its minimum at `b`.  In the windows between levels that separate these
parameters the diagram reads a maximum, no node, a positive crossing, a positive crossing, no
node and a minimum.

## Main results

* `IsRingPicture.crossParam_mem`: `0 < q < b`.
* `IsRingPicture.isWordIn_cap`, `isWordIn_nil`, `isWordIn_cross`, `isWordIn_cup`: the windows.
-/

open Set TangleB Autonomous.WordCat
open scoped Real ContDiff

noncomputable section

namespace Kontsevich.Insertion.IsRingPicture

variable {k : ℕ} {T : TangleB 0 k} {T' : TangleB 0 (k + 1)} {i : Fin k} {τ₀ a b c ρ u v : ℝ}
  {L R : List Bool} (h : IsRingPicture T T' i τ₀ a b c ρ u v L R)
include h

/-- The crossings lie inside the ring. -/
theorem crossParam_mem : 0 < crossParam a b c ∧ crossParam a b c < b := by
  have ha : 0 < a := h.c_pos.trans h.c_lt
  have h1 : (c / a) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_of_pos (div_pos h.c_pos ha), div_lt_one ha]
    exact h.c_lt
  have h2 : 0 < (c / a) ^ 2 := pow_pos (div_pos h.c_pos ha) 2
  exact ⟨mul_pos h.b_pos (Real.sqrt_pos.2 (sub_pos.2 h1)), mul_lt_of_lt_one_right h.b_pos
    ((Real.sqrt_lt' one_pos).2 (by linarith))⟩

/-- The crossing levels. -/
theorem isLayerAt_cross {s : ℝ} (hs : |s| = crossParam a b c) :
    T'.IsLayerAt 0 T'.width (T.circle i (τ₀ + s)).2.2
      ⟨L, .box (true, true, true), false :: R⟩ := by
  obtain ⟨hq0, hqb⟩ := h.crossParam_mem
  have hsb : |s| < b := hs ▸ hqb
  have hsρ : |s| ≤ ρ := hsb.le.trans h.b_lt.le
  obtain ⟨hr, hC, hlr, h0r, -, -, heq⟩ := h.ringJet_pair hsb
  have hx := heq.2 hs
  set r := √(1 - (s / b) ^ 2)
  set jl := ringJet T i τ₀ a b c s (-r) with hjl
  set jr := ringJet T i τ₀ a b c s r with hjr
  set j₀ := strandJet T i τ₀ s with hj₀
  obtain ⟨jL, jR, eL, eR, -, hL, hR, pL, pR, -, hT'⟩ := h.exists_levelLists hsρ
  have hl : IsLevelList T' (T.circle i (τ₀ + s)).2.2 (jL ++ [j₀, jl, jr] ++ jR) :=
    hT' _ fun j => by simp [hC, or_and_right, exists_or, jl, jr, j₀]
  have hC1 : ∀ C, C = -r ∨ C = r → C ^ 2 ≤ 1 := fun C hC' => by
    rw [(hC C).2 hC']; linarith [sq_nonneg (s / b)]
  obtain ⟨⟨hu, hv⟩, -⟩ := h.mid_window hsρ (hC1 _ (Or.inl rfl))
  obtain ⟨-, hru, hrv⟩ := h.mid_window hsρ (hC1 _ (Or.inr rfl))
  have h0 : j₀.2.2.2 < 0 := h.strandJet_down hsρ
  have hnl : jl.2.2.2 < 0 := (h.ringJet_vert hsρ _).1.2 (neg_neg_of_pos hr)
  have hnr : 0 < jr.2.2.2 := lt_of_le_of_ne
    (not_lt.1 fun e => hr.not_gt ((h.ringJet_vert hsρ _).1.1 e))
    fun e => hr.ne' ((h.ringJet_vert hsρ _).2.1 e.symm)
  have hmem : ∀ j ∈ jL ++ [j₀, jl, jr] ++ jR, j ∈ jL ∨ j = j₀ ∨ j = jl ∨ j = jr ∨ j ∈ jR :=
    fun j hj => by simpa [or_assoc] using hj
  refine ⟨T'.isClearLevel_zero_width _, j₀.1.1, h.u_pos.trans hu,
    h.width_eq.symm ▸ hv.trans h.v_lt, ?_, ?_, ?_⟩
  · have hjl : jl ∈ T'.jets := ((hl jl).1 (by simp)).1
    have hjl0 : proj jl.1 = (j₀.1.1, (T.circle i (τ₀ + s)).2.2) :=
      Prod.ext hx ((hl jl).1 (by simp)).2
    have hj0 : j₀ ∈ T'.jets := ((hl j₀).1 (by simp)).1
    have hj00 : proj j₀.1 = (j₀.1.1, (T.circle i (τ₀ + s)).2.2) := rfl
    have honly : ∀ j ∈ T'.jets, proj j.1 = (j₀.1.1, (T.circle i (τ₀ + s)).2.2) →
        j.1 = jl.1 ∨ j.1 = j₀.1 := by
      intro j hj hp
      have hx' : j.1.1 = j₀.1.1 := (Prod.ext_iff.1 hp).1
      rcases hmem j ((hl j).2 ⟨hj, (Prod.ext_iff.1 hp).2⟩) with h1 | rfl | rfl | rfl | h1
      · linarith [(hL j h1).1]
      · exact Or.inr rfl
      · exact Or.inl rfl
      · linarith
      · linarith [(hR j h1).1]
    have hs0 : s ≠ 0 := fun e => by simp [e] at hs; linarith
    have hy : jl.1.2.1 = j₀.1.2.1 + a * (s / b) := by simp [jl, j₀, ringJet, strandJet]
    have ha : 0 < a := h.c_pos.trans h.c_lt
    have hd : (deriv (T.circle i) (τ₀ + s)).2.2 < 0 := (h.strand s hsρ).1
    have hb := h.b_pos
    have hslope : jl.2.1 / jl.2.2.2 =
        j₀.2.1 / j₀.2.2.2 + a * (s / b) / (b * r * (deriv (T.circle i) (τ₀ + s)).2.2) := by
      have : jl.2.2.2 = 2 * π * (b * r) * (deriv (T.circle i) (τ₀ + s)).2.2 := by
        simp [jl, ringJet]
      rw [this]
      simp only [jl, j₀, ringJet, strandJet, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
    have hden : b * r * (deriv (T.circle i) (τ₀ + s)).2.2 < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hb hr) hd
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have hsb' : a * (s / b) < 0 := mul_neg_of_pos_of_neg ha (div_neg_of_neg_of_pos hneg hb)
      refine ⟨jl, hjl, j₀, hj0, hjl0, hj00, by linarith, honly, hnl.ne, h0.ne, ?_, ?_, ?_, ?_⟩
      · linarith [div_pos_of_neg_of_neg hsb' hden]
      · exact iff_of_true rfl (by linarith)
      · exact iff_of_true rfl hnl
      · exact iff_of_true rfl h0
    · have hsb' : 0 < a * (s / b) := mul_pos ha (div_pos hpos hb)
      refine ⟨j₀, hj0, jl, hjl, hj00, hjl0, by linarith,
        fun j hj hp => (honly j hj hp).symm, h0.ne, hnl.ne, ?_, ?_, ?_, ?_⟩
      · linarith [div_neg_of_pos_of_neg hsb' hden]
      · exact iff_of_true rfl (by linarith)
      · exact iff_of_true rfl h0
      · exact iff_of_true rfl hnl
  · have hA := hl.isStrandWord pL (fun j hj => (hL j hj).2) (x₀ := 0) (x₁ := j₀.1.1) fun j => ?_
    · rwa [eL] at hA
    refine ⟨fun hj => ⟨by simp [hj], ?_, (hL j hj).1.trans hu⟩, fun ⟨hj, _, hlt⟩ => ?_⟩
    · exact (T'.fst_mem_Ioo_of_mem_jets ((hl j).1 (by simp [hj])).1).1
    · rcases hmem j hj with h1 | rfl | rfl | rfl | h1
      · exact h1
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hx hlt.ne
      · exact absurd h0r hlt.not_gt
      · linarith [(hR j h1).1]
  · have hA := hl.isStrandWord (A := jr :: jR) (x₀ := j₀.1.1) (x₁ := T'.width)
      (List.pairwise_cons.2 ⟨fun j hj => hrv.trans (hR j hj).1, pR⟩)
      (fun j hj => (List.mem_cons.1 hj).elim (fun e => e ▸ hnr.ne') fun h1 => (hR j h1).2)
      fun j => ?_
    · simpa [jetSigns, ← eR, hnr.not_gt] using hA
    refine ⟨fun hj => ⟨by simp at hj ⊢; tauto, ?_, ?_⟩, fun ⟨hj, hlt, _⟩ => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | h1
      · exact h0r
      · exact hv.trans (hR j h1).1
    · exact (T'.fst_mem_Ioo_of_mem_jets ((hl j).1 (by simp at hj ⊢; tauto)).1).2
    · rcases hmem j hj with h1 | rfl | rfl | rfl | h1
      · linarith [(hL j h1).1]
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hx hlt.ne'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h1

/-- The height along the ring near its extrema. -/
theorem iteratedDeriv_two_ring {u' : ℝ} (hu' : Real.cos (2 * π * u') = 0) :
    iteratedDeriv 2 (fun τ => (T'.comp (Sum.inr (Fin.last k)) τ).2.2) u' =
      (deriv (T.circle i) (τ₀ + -(b * Real.sin (2 * π * u')))).2.2 *
        (4 * π ^ 2 * (b * Real.sin (2 * π * u'))) := by
  set φ : ℝ → ℝ := fun τ => -(b * Real.sin (2 * π * τ)) with hφdef
  have hφ1 : ∀ τ, HasDerivAt φ (-(2 * π * (b * Real.cos (2 * π * τ)))) τ := fun τ => by
    have h1 : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 * π)
    exact (((Real.hasDerivAt_sin _).comp τ h1).const_mul b).neg.congr_deriv (by ring)
  have hφ2 : iteratedDeriv 2 φ u' = 4 * π ^ 2 * (b * Real.sin (2 * π * u')) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv φ = fun τ =>
      -(2 * π * (b * Real.cos (2 * π * τ))) from funext fun τ => (hφ1 τ).deriv]
    have h1 : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) u' := by
      simpa using (hasDerivAt_id u').const_mul (2 * π)
    exact ((((Real.hasDerivAt_cos _).comp u' h1).const_mul b).const_mul (2 * π)).neg.deriv.trans
      (by ring)
  have hg : ContDiff ℝ ∞ fun s => (T.circle i (τ₀ + s)).2.2 :=
    (T.contDiff_comp_height (Sum.inr i)).comp (contDiff_const.add contDiff_id)
  have hφc : ContDiff ℝ 2 φ :=
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).neg
  have he : (fun τ => (T'.comp (Sum.inr (Fin.last k)) τ).2.2) =
      fun τ => (T.circle i (τ₀ + φ τ)).2.2 := funext fun τ => by
    show (T'.circle (Fin.last k) τ).2.2 = _
    rw [h.circle_last]
    simp [ringCurve, φ]
  rw [he, iteratedDeriv_two_comp hg hφc.contDiffAt, (hφ1 u').deriv, hφ2,
    (HasDerivAt.comp_const_add τ₀ (φ u')
      (hasStrictDerivAt_height T i (τ₀ + φ u')).hasDerivAt).deriv, hu']
  simp [φ]

/-- The two extreme levels. -/
theorem isLayerAt_turn {s u' : ℝ} (hs : |s| = b) (hu : Real.cos (2 * π * u') = 0)
    (hsu : s = -(b * Real.sin (2 * π * u'))) :
    T'.IsLayerAt 0 T'.width (T.circle i (τ₀ + s)).2.2
      (if s < 0 then ⟨L ++ [true], .cap false, R⟩ else ⟨L ++ [true], .cup true, R⟩) := by
  have hb := h.b_pos
  have ha : 0 < a := h.c_pos.trans h.c_lt
  have hsρ : |s| ≤ ρ := hs.le.trans h.b_lt.le
  have hC : ∀ C, C ^ 2 = 1 - (s / b) ^ 2 ↔ C = 0 := fun C => by
    rw [div_pow, ← sq_abs s, hs, div_self (pow_ne_zero 2 hb.ne'), sub_self]
    simp
  set jm := ringJet T i τ₀ a b c s 0 with hjm
  set j₀ := strandJet T i τ₀ s
  obtain ⟨jL, jR, eL, eR, hpw, hL, hR, pL, pR, -, hT'⟩ := h.exists_levelLists hsρ
  have hl : IsLevelList T' (T.circle i (τ₀ + s)).2.2 (jL ++ [j₀, jm] ++ jR) :=
    hT' _ fun j => by simp [hC, jm, j₀]
  obtain ⟨⟨h0u, h0v⟩, hmu, hmv⟩ := h.mid_window hsρ (C := 0) (by norm_num)
  have hx : j₀.1.1 < jm.1.1 := by
    simp [jm, j₀, ringJet, strandJet]
    exact h.c_pos
  have h0 : j₀.2.2.2 < 0 := h.strandJet_down hsρ
  have hmem : ∀ j ∈ jL ++ [j₀, jm] ++ jR, j ∈ jL ∨ j = j₀ ∨ j = jm ∨ j ∈ jR :=
    fun j hj => by simpa [or_assoc] using hj
  have hring : (T'.comp (Sum.inr (Fin.last k)) u', deriv (T'.comp (Sum.inr (Fin.last k))) u') =
      jm := by
    show (T'.circle (Fin.last k) u', deriv (T'.circle (Fin.last k)) u') = _
    rw [h.ring_eq_ringJet, hjm, hu, ← hsu]
  have hring1 := congrArg Prod.fst hring
  have hring2 := congrArg Prod.snd hring
  dsimp only at hring1 hring2
  have hturn : ∀ top dir : Bool, (top = decide (s < 0)) → (dir = decide (0 < s)) →
      T'.IsTurn (jm.1.1, (T.circle i (τ₀ + s)).2.2) top dir := by
    intro top dir htop hdir
    have hs0 : s ≠ 0 := fun e => by simp [e] at hs; linarith
    refine ⟨Sum.inr (Fin.last k), u', mem_univ _, ?_, ?_, ?_, ?_, ?_, fun j hj hp => ?_⟩
    · rw [hring1]
      exact Prod.ext rfl ((hl jm).1 (by simp)).2
    · rw [hring2]
      exact (h.ringJet_vert hsρ 0).2.2 rfl
    · rw [h.iteratedDeriv_two_ring hu, ← hsu, show b * Real.sin (2 * π * u') = -s by linarith]
      have hd := (h.strand s hsρ).1
      have h4 : 0 < 4 * π ^ 2 := by positivity
      rcases lt_or_gt_of_ne hs0 with hneg | hpos
      · rw [if_pos (by simp [htop, hneg])]
        exact mul_neg_of_neg_of_pos hd (mul_pos h4 (neg_pos.2 hneg))
      · rw [if_neg (by simp [htop, hpos.le])]
        exact mul_pos_of_neg_of_neg hd (mul_neg_of_pos_of_neg h4 (neg_neg_of_pos hpos))
    · rw [hring2]
      simp [jm, ringJet, Real.pi_ne_zero, ha.ne', hb.ne', hs0]
    · rw [hring2, hdir, decide_eq_true_eq]
      simp only [jm, ringJet, mul_zero, neg_zero, zero_smul, zero_add]
      constructor
      · exact fun hp => mul_pos Real.two_pi_pos (mul_pos ha (div_pos hp hb))
      · intro hp
        rcases lt_or_gt_of_ne hs0 with hneg | hpos
        · exact absurd hp (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le
            (mul_nonpos_of_nonneg_of_nonpos ha.le (div_nonpos_of_nonpos_of_nonneg hneg.le hb.le))))
        · exact hpos
    · rw [hring1]
      have hx' : j.1.1 = jm.1.1 := (Prod.ext_iff.1 hp).1
      rcases hmem j ((hl j).2 ⟨hj, (Prod.ext_iff.1 hp).2⟩) with h1 | rfl | rfl | h1
      · linarith [(hL j h1).1]
      · exact absurd hx' hx.ne
      · rfl
      · linarith [(hR j h1).1]
  have hleft : T'.IsStrandWord 0 jm.1.1 (T.circle i (τ₀ + s)).2.2 (L ++ [true]) := by
    have hA := hl.isStrandWord (A := jL ++ [j₀]) (x₀ := 0) (x₁ := jm.1.1)
      (List.pairwise_append.2 ⟨pL, List.pairwise_singleton _ _, fun j hj j' hj' => by
        rw [List.mem_singleton.1 hj']; linarith [(hL j hj).1]⟩)
      (fun j hj => (List.mem_append.1 hj).elim (fun h1 => (hL j h1).2)
        fun h1 => List.mem_singleton.1 h1 ▸ h0.ne) fun j => ?_
    · simpa [jetSigns, ← eL, h0] using hA
    refine ⟨fun hj => ⟨by simp at hj ⊢; tauto, ?_, ?_⟩, fun ⟨hj, _, hlt⟩ => ?_⟩
    · exact (T'.fst_mem_Ioo_of_mem_jets ((hl j).1 (by simp at hj ⊢; tauto)).1).1
    · rcases List.mem_append.1 hj with h1 | h1
      · linarith [(hL j h1).1]
      · rw [List.mem_singleton.1 h1]; exact hx
    · rcases hmem j hj with h1 | rfl | rfl | h1
      · simp [h1]
      · simp
      · exact absurd hlt (lt_irrefl _)
      · linarith [(hR j h1).1]
  have hright : T'.IsStrandWord jm.1.1 T'.width (T.circle i (τ₀ + s)).2.2 R := by
    have hA := hl.isStrandWord pR (fun j hj => (hR j hj).2) (x₀ := jm.1.1) (x₁ := T'.width)
      fun j => ?_
    · rwa [eR] at hA
    refine ⟨fun hj => ⟨by simp [hj], hmv.trans (hR j hj).1, ?_⟩, fun ⟨hj, hlt, _⟩ => ?_⟩
    · exact (T'.fst_mem_Ioo_of_mem_jets ((hl j).1 (by simp [hj])).1).2
    · rcases hmem j hj with h1 | rfl | rfl | h1
      · linarith [(hL j h1).1]
      · exact absurd hx hlt.not_gt
      · exact absurd hlt (lt_irrefl _)
      · exact h1
  have hin : 0 < jm.1.1 ∧ jm.1.1 < T'.width :=
    T'.fst_mem_Ioo_of_mem_jets ((hl jm).1 (by simp)).1
  split_ifs with hneg
  · exact ⟨T'.isClearLevel_zero_width _, jm.1.1, hin.1, hin.2,
      hturn true false (by simp [hneg]) (by simp [hneg.le]), hleft, hright⟩
  · have hpos : 0 < s := lt_of_le_of_ne (not_lt.1 hneg) fun e => by simp [← e] at hs; linarith
    exact ⟨T'.isClearLevel_zero_width _, jm.1.1, hin.1, hin.2,
      hturn false true (by simp [hpos.le]) (by simp [hpos]), hleft, hright⟩

/-- A level of the band that is not one of the four nodes is regular. -/
theorem exists_isLevelWord {s : ℝ} (hs : |s| ≤ ρ) (hb : |s| ≠ b) (hq : |s| ≠ crossParam a b c) :
    ∃ l, T'.IsLevelWord 0 T'.width (T.circle i (τ₀ + s)).2.2 l := by
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · exact ⟨_, h.isLevelWord_in hlt hq⟩
  · exact ⟨_, h.isLevelWord_out hs hgt⟩

/-- A window of the band with one node, or with none, reads its slab. -/
theorem isWordIn_band {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) (h1 : -ρ ≤ s₁) (h2 : s₂ ≤ ρ)
    (o : Option (ℝ × Slab RibbonCat.sig))
    (ho : ∀ e ∈ o, s₁ < e.1 ∧ e.1 < s₂ ∧
      T'.IsLayerAt 0 T'.width (T.circle i (τ₀ + e.1)).2.2 e.2)
    (hreg : ∀ s ∈ Icc s₁ s₂, (∀ e ∈ o, s ≠ e.1) → |s| ≠ b ∧ |s| ≠ crossParam a b c) :
    T'.IsWordIn 0 T'.width (T.circle i (τ₀ + s₂)).2.2 (T.circle i (τ₀ + s₁)).2.2 []
      (o.map Prod.snd).toList := by
  have hanti := h.strictAntiOn_height
  have hsub : Icc s₁ s₂ ⊆ Icc (-ρ) ρ := Icc_subset_Icc h1 h2
  have hregz : ∀ z ∈ Icc (T.circle i (τ₀ + s₂)).2.2 (T.circle i (τ₀ + s₁)).2.2,
      z ∉ (o.map fun e => (T.circle i (τ₀ + e.1)).2.2).toList →
        ∃ l, T'.IsLevelWord 0 T'.width z l := by
    intro z hz hn
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' h12
      (continuous_snd.comp (continuous_snd.comp ((T.circle_contDiff i).continuous.comp
        (continuous_const.add continuous_id)))).continuousOn
      (hz : z ∈ Icc ((fun s => (T.circle i (τ₀ + s)).2.2) s₂)
        ((fun s => (T.circle i (τ₀ + s)).2.2) s₁))
    obtain ⟨hb, hq⟩ := hreg s hs fun e he e' => hn (by
      rw [Option.mem_def.1 he]
      simp [e'])
    exact h.exists_isLevelWord (abs_le.2 (hsub hs)) hb hq
  cases o with
  | none =>
    exact isWordIn_of_forall₂_isLayerAt List.Pairwise.nil
      (fun _ hz => absurd hz List.not_mem_nil) List.Forall₂.nil fun z hz _ => hregz z hz (by simp)
  | some e =>
    obtain ⟨he1, he2, hlay⟩ := ho e rfl
    refine isWordIn_of_forall₂_isLayerAt (List.pairwise_singleton _ _) ?_
      (List.Forall₂.cons hlay List.Forall₂.nil) fun z hz hn => hregz z hz (by simpa using hn)
    intro z hz
    rw [List.mem_singleton.1 hz]
    exact ⟨hanti (hsub ⟨he1.le, he2.le⟩) (hsub ⟨h12, le_rfl⟩) he2,
      hanti (hsub ⟨le_rfl, h12⟩) (hsub ⟨he1.le, he2.le⟩) he1⟩

/-- **The window of the maximum.** -/
theorem isWordIn_cap {r : ℝ} (hr : crossParam a b c < r) (hr' : r < b) :
    T'.IsWordIn 0 T'.width (T.circle i (τ₀ + -r)).2.2 (T.circle i (τ₀ + -ρ)).2.2 []
      [⟨L ++ [true], .cap false, R⟩] := by
  obtain ⟨hq0, -⟩ := h.crossParam_mem
  have hb := h.b_lt
  have hl := h.isLayerAt_turn (s := -b) (u' := 1 / 4) (by rw [abs_neg, abs_of_pos h.b_pos])
    (by rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two])
    (by rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two, mul_one])
  rw [if_pos (neg_neg_of_pos h.b_pos)] at hl
  refine h.isWordIn_band (by linarith) le_rfl (by linarith)
    (some (-b, ⟨L ++ [true], .cap false, R⟩)) ?_ ?_
  · intro e he
    obtain rfl := Option.some.inj he
    exact ⟨by linarith, by linarith, hl⟩
  · intro s hs hne
    have hs' : |s| = -s := abs_of_nonpos (by linarith [hs.2])
    rw [hs']
    exact ⟨fun e => hne _ rfl (by dsimp only; linarith), fun e => by linarith [hs.2]⟩

/-- **The window of the minimum.** -/
theorem isWordIn_cup {r : ℝ} (hr : crossParam a b c < r) (hr' : r < b) :
    T'.IsWordIn 0 T'.width (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ + r)).2.2 []
      [⟨L ++ [true], .cup true, R⟩] := by
  obtain ⟨hq0, -⟩ := h.crossParam_mem
  have hb := h.b_lt
  have hc : Real.cos (2 * π * (3 / 4)) = 0 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hl := h.isLayerAt_turn (s := b) (u' := 3 / 4) (abs_of_pos h.b_pos) hc
    (by rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two,
      mul_neg, mul_one, neg_neg])
  rw [if_neg (not_lt.2 h.b_pos.le)] at hl
  refine h.isWordIn_band (by linarith) (by linarith) le_rfl
    (some (b, ⟨L ++ [true], .cup true, R⟩)) ?_ ?_
  · intro e he
    obtain rfl := Option.some.inj he
    exact ⟨by linarith, by linarith, hl⟩
  · intro s hs hne
    rw [abs_of_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ s)]
    exact ⟨fun e => hne _ rfl (by dsimp only; linarith), fun e => by linarith [hs.1]⟩

/-- **A window without nodes.** -/
theorem isWordIn_nil {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂)
    (hin : crossParam a b c < s₁ ∧ s₂ < b ∨ -b < s₁ ∧ s₂ < -crossParam a b c) :
    T'.IsWordIn 0 T'.width (T.circle i (τ₀ + s₂)).2.2 (T.circle i (τ₀ + s₁)).2.2 [] [] := by
  obtain ⟨hq0, hqb⟩ := h.crossParam_mem
  have hb := h.b_lt
  refine h.isWordIn_band h12 (by rcases hin with h1 | h1 <;> linarith [h1.1])
    (by rcases hin with h1 | h1 <;> linarith [h1.2]) none (fun e he => by simp at he) ?_
  intro s hs _
  rcases hin with h1 | h1
  · rw [abs_of_pos (by linarith [hs.1, h1.1] : 0 < s)]
    exact ⟨fun e => by linarith [hs.2, h1.2], fun e => by linarith [hs.1, h1.1]⟩
  · rw [abs_of_neg (by linarith [hs.2, h1.2] : s < 0)]
    exact ⟨fun e => by linarith [hs.1, h1.1], fun e => by linarith [hs.2, h1.2]⟩

/-- **A window with a crossing.** -/
theorem isWordIn_cross {s₁ s₂ : ℝ} (h1 : -b < s₁) (h2 : s₂ < b)
    (hin : 0 ≤ s₁ ∧ s₁ < crossParam a b c ∧ crossParam a b c < s₂ ∨
      s₁ < -crossParam a b c ∧ -crossParam a b c < s₂ ∧ s₂ ≤ 0) :
    T'.IsWordIn 0 T'.width (T.circle i (τ₀ + s₂)).2.2 (T.circle i (τ₀ + s₁)).2.2 []
      [⟨L, .box (true, true, true), false :: R⟩] := by
  obtain ⟨hq0, -⟩ := h.crossParam_mem
  have hb := h.b_lt
  rcases hin with ⟨g0, g1, g2⟩ | ⟨g1, g2, g0⟩
  · refine h.isWordIn_band (by linarith) (by linarith) (by linarith)
      (some (crossParam a b c, ⟨L, .box (true, true, true), false :: R⟩)) ?_ ?_
    · intro e he
      obtain rfl := Option.some.inj he
      exact ⟨g1, g2, h.isLayerAt_cross (abs_of_pos hq0)⟩
    · intro s hs hne
      rw [abs_of_nonneg (g0.trans hs.1)]
      exact ⟨fun e => by linarith [hs.2], fun e => hne _ rfl e⟩
  · refine h.isWordIn_band (by linarith) (by linarith) (by linarith)
      (some (-crossParam a b c, ⟨L, .box (true, true, true), false :: R⟩)) ?_ ?_
    · intro e he
      obtain rfl := Option.some.inj he
      exact ⟨g1, g2, h.isLayerAt_cross (by rw [abs_neg, abs_of_pos hq0])⟩
    · intro s hs hne
      rw [abs_of_nonpos (hs.2.trans g0)]
      exact ⟨fun e => by linarith [hs.1], fun e => hne _ rfl (by dsimp only; linarith)⟩

end Kontsevich.Insertion.IsRingPicture
