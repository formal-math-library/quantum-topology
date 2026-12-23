/-
The arcs of a fingered twisted diagram outside its collar, and all arcs together.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Ends

/-!
# All arcs

The stretch of an old arc off the loop is a new arc.  With the segments in the strip this gives an
arc for every end of the new code.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.hasArc_fingerEdge`: the arcs.
* `FloerTheory.BorderedUniqueness.FingerDrawing.fingerEdge_ne`: no end is joined to itself.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable {g m n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}

/-- The ends along the loop are joined among themselves. -/
theorem isLoopEnd_edge (s : TwistSite p₀ edge low P n) {d : Fin m × ZMod 4}
    (h : IsLoopEnd s d) : IsLoopEnd s (edge d) := by
  obtain ⟨k, hk, rfl | rfl⟩ := h
  · rw [s.edge_pt k hk]
    rcases hk.lt_or_eq with q | rfl
    · exact ⟨k + 1, q, .inr rfl⟩
    · refine ⟨0, Nat.zero_le _, .inr ?_⟩
      rw [s.pt_succ_last, s.dir_succ_last, s.pt_zero, s.dir_zero]
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · refine ⟨n, le_rfl, .inl ?_⟩
      rw [s.pt_zero, s.dir_zero, ← s.edge_edge (s.pt n, s.dir n), s.edge_pt n le_rfl,
        s.pt_succ_last, s.dir_succ_last]
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      refine ⟨i, by omega, .inl ?_⟩
      rw [← s.edge_edge (s.pt i, s.dir i), s.edge_pt i (by omega)]

theorem endImage_injective (s : TwistSite p₀ edge low P n) : Function.Injective s.endImage := by
  intro x y e
  rcases s.endImage_cases x with rfl | ⟨k, hk, hk', rfl⟩ | ⟨ex, hx, -⟩ <;>
    rcases s.endImage_cases y with rfl | ⟨i, hi, hi', rfl⟩ | ⟨ey, hy, -⟩
  · rfl
  · rw [s.endImage_three, s.endImage_left hi hi'] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain rfl := s.copy_injOn ⟨hi.trans hi', le_rfl⟩ ⟨hi, hi'⟩ e1
    rw [s.fwd_of_pos hi] at e2
    exact absurd e2 (TwistSite.self_ne_add _ (by decide))
  · rw [s.endImage_three, ey] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [s.copy_zero, old_inj] at e1
      exact absurd (Prod.ext e1.symm (by simpa using e2.symm)) hy
    · exact absurd e1 (s.copy_ne_old hn le_rfl _)
  · rw [s.endImage_three, s.endImage_left hk hk'] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain rfl := s.copy_injOn ⟨hk, hk'⟩ ⟨hk.trans hk', le_rfl⟩ e1
    rw [s.fwd_of_pos hk] at e2
    exact absurd e2.symm (TwistSite.self_ne_add _ (by decide))
  · rw [s.endImage_left hk hk', s.endImage_left hi hi'] at e
    obtain rfl := s.copy_injOn ⟨hk, hk'⟩ ⟨hi, hi'⟩ (Prod.ext_iff.1 e).1
    rfl
  · rw [s.endImage_left hk hk', ey] at e
    exact absurd (Prod.ext_iff.1 e).1 (s.copy_ne_old hk hk' _)
  · rw [s.endImage_three, ex] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [s.copy_zero, old_inj] at e1
      exact absurd (Prod.ext e1 (by simpa using e2)) hx
    · exact absurd e1.symm (s.copy_ne_old hn le_rfl _)
  · rw [s.endImage_left hi hi', ex] at e
    exact absurd (Prod.ext_iff.1 e).1.symm (s.copy_ne_old hi hi' _)
  · rw [ex, ey] at e
    exact Prod.ext (old_inj.1 (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

variable {R : ℕ}

theorem fingerEnd_injective (s : TwistSite p₀ edge low P n) (hR : R ≤ n) :
    Function.Injective (fingerEnd s R) := by
  have key : ∀ d, (fingerSite s R (fingerEnd s R d).1, (fingerEnd s R d).2) = d := by
    rintro ⟨q, j⟩
    by_cases hc : IsCrossed s R (q, j)
    · obtain ⟨h1, h2, h3⟩ := hc
      have hq : s.copy (place s q) = q := (copy_place s h1).2
      simp only at h3 h1 h2
      obtain ⟨k, hk⟩ : ∃ k, place s q = k := ⟨_, rfl⟩
      rw [hk] at hq h1 h2 h3
      subst hq h3
      rw [fingerEnd_crossed s R h1 h2 hR, fingerSite_far s R h1 h2]
    · rw [fingerEnd_of_not s R hc]
      exact Prod.ext (fingerSite_kept s R q) rfl
  exact (show Function.LeftInverse
    (fun d : Fin (m + n + (R + R)) × ZMod 4 => (fingerSite s R d.1, d.2)) _ from key).injective

/-- No end is joined to itself. -/
theorem fingerEdge_ne (s : TwistSite p₀ edge low P n) (hedge : ∀ d, edge d ≠ d) (hR : R ≤ n)
    (d : Fin (m + n + (R + R)) × ZMod 4) : fingerEdge s R d ≠ d := by
  have hsame : ∀ (a : ZMod 4), a + 1 ≠ a + 3 := fun a => TwistSite.add_ne_add_of_ne _ (by decide)
  have hfar : ∀ k, k < R → far s R k ≠ far s R (k + 1) := fun k hk e => by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [far_zero] at e
      exact kept_ne_far s R (Nat.succ_pos 0) hk _ e
    · rw [far_of_pos s R hk1 hk.le, far_of_pos s R (Nat.succ_pos k) hk] at e
      have := congrArg Fin.val e
      simp at this
      omega
  have hnear : ∀ k, k < R → near s R k ≠ near s R (k + 1) := fun k hk e => by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [near_zero] at e
      exact kept_ne_near s R (Nat.succ_pos 0) hk _ e
    · rw [near_of_pos s R hk1 hk.le, near_of_pos s R (Nat.succ_pos k) hk] at e
      have := congrArg Fin.val e
      simp at this
      omega
  have htip : 1 ≤ R → far s R R ≠ near s R R := fun h e => by
    rw [far_of_pos s R h le_rfl, near_of_pos s R h le_rfl] at e
    have := congrArg Fin.val e
    simp at this
    omega
  rcases finger_end_cases s R hR d with ⟨e, he, rfl⟩ |
    ⟨k, h, h', rfl | rfl | rfl | rfl⟩ | ⟨k, h, rfl | rfl | rfl | rfl⟩ | ⟨h, rfl | rfl⟩
  · rw [fingerEdge_fingerEnd s R hR he]
    refine fun q => ?_
    have q := fingerEnd_injective s hR q
    rcases s.end_cases e with ⟨x, rfl⟩ | ⟨k, h, h', rfl⟩ | ⟨k, h, h', rfl⟩ | ⟨k, h, rfl⟩ |
      ⟨k, h, rfl⟩
    · rw [s.twistEdge_endImage] at q
      exact hedge x (endImage_injective s q)
    · rw [s.twistEdge_pt h h'] at q
      exact hsame _ (Prod.ext_iff.1 q).2.symm
    · rw [s.twistEdge_copy_three h h'] at q
      exact hsame _ (Prod.ext_iff.1 q).2
    · rw [s.twistEdge_copy_two h] at q
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [s.copy_zero] at q
        exact s.copy_ne_old (Nat.succ_pos 0) h _ (Prod.ext_iff.1 q).1.symm
      · have := s.copy_injOn ⟨hk, h.le⟩ ⟨Nat.succ_pos k, h⟩ (Prod.ext_iff.1 q).1
        omega
    · rw [s.twistEdge_fwd h] at q
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [s.copy_zero] at q
        exact s.copy_ne_old (Nat.succ_pos 0) h _ (Prod.ext_iff.1 q).1
      · have := s.copy_injOn ⟨Nat.succ_pos k, h⟩ ⟨hk, h.le⟩ (Prod.ext_iff.1 q).1
        omega
  · rw [fingerEdge_crossed s R h h' hR]
    exact fun q => hsame _ (Prod.ext_iff.1 q).2.symm
  · rw [fingerEdge_near_three s R h h']
    exact fun q => hsame _ (Prod.ext_iff.1 q).2
  · rw [fingerEdge_near_one s R h h']
    exact fun q => hsame _ (Prod.ext_iff.1 q).2.symm
  · rw [fingerEdge_far_three s R h h']
    exact fun q => hsame _ (Prod.ext_iff.1 q).2
  · rw [fingerEdge_far_fwd s R h]
    exact fun q => hfar k h (Prod.ext_iff.1 q).1.symm
  · rw [fingerEdge_far_two s R h]
    exact fun q => hfar k h (Prod.ext_iff.1 q).1
  · rw [fingerEdge_near_fwd s R hR h]
    exact fun q => hnear k h (Prod.ext_iff.1 q).1.symm
  · rw [fingerEdge_near_two s R h]
    exact fun q => hnear k h (Prod.ext_iff.1 q).1
  · rw [fingerEdge_far_tip s R h]
    exact fun q => htip h (Prod.ext_iff.1 q).1.symm
  · rw [fingerEdge_near_tip s R h]
    exact fun q => htip h (Prod.ext_iff.1 q).1

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}
  {up : Fin m → Fin (g + 1)} {θ : ℕ → ℝ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w}

namespace IsSetting

variable (hS : IsSetting W a b l pt c z₀ s up θ R)
include hS

theorem curves_subset :
    ((⋃ i, range (a i)) ∪ ⋃ j, range (l j)) ∪ ⋃ j, range (b j) ⊆ C ∩ U := by
  refine union_subset (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_))
    (iUnion_subset fun j => ?_)
  exacts [(hS.diagram.lower_isEmbedding.1 i).2, (hS.diagram.lower_isEmbedding.2 j).2,
    (hS.diagram.upper_isEmbedding j).2]

/-- The stretch puts the old curves off the loop and the crossings onto the new ones. -/
theorem stretchMap_mem_curves {x : M}
    (hx : x ∈ ((⋃ i, range (a i)) ∪ ⋃ j, range (l j)) ∪ ⋃ j, range (b j))
    (hl : x ∉ range (l 0)) (hpt : x ∉ range pt) :
    stretchMap W n R θ x ∈
        ((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j) ∧
      stretchMap W n R θ x ∉ range (newPoint (n := n) W pt R θ) := by
  have h := hS.knots
  have hxS := hS.curves_subset hx
  obtain ⟨-, hp0, -, hrange⟩ := hS.code.1
  have hcross : x ∈ (⋃ i, range (a i)) ∪ ⋃ j, range (l j) → x ∈ (⋃ j, range (b j)) → False :=
    fun hA hB => hpt ((hrange x).2 (.inr ⟨hA, hB⟩))
  by_cases hs : x ∈ range (strip W)
  swap
  · have e : stretchMap W n R θ x = x :=
      stretchMap_of_notMem W h fun ⟨p, _, q⟩ => hs ⟨p, q⟩
    have hloop := mem_movedLoops_iff_of_notMem W h (l := l) hxS hs
    rw [e]
    refine ⟨by simpa only [mem_union, mem_iUnion, hloop] using hx, ?_⟩
    rw [hS.newPoint_spec.2.2.2]
    rintro (q | ⟨hA, hB⟩)
    · rw [hS.pushTwist_extra] at q
      exact hpt ⟨p₀, q.symm⟩
    · exact hcross (by simpa only [mem_union, mem_iUnion, hloop] using hA) hB
  obtain ⟨⟨t, v⟩, e'⟩ := hs
  set y : ℝ := (projIcc (-1 : ℝ) 1 (by norm_num) v : ℝ) with hy_def
  have hy : y ∈ Icc (-1 : ℝ) 1 := Subtype.coe_prop _
  have e'' : strip W (t, y) = x := by
    rw [← e', strip, strip]
    simp only [hy_def]
    rw [projIcc_of_mem _ hy]
  subst e''
  have hy0 : y ≠ 0 := fun q =>
    hl ((strip_mem_range_loop_zero_iff W hS.annulus_zero (p := (t, y)) hy).2 q)
  have hold : (∃ i : ℤ, t + i = 0) ∨ (t, y) ∈ fibres n θ := by
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two,
      strip_notMem_range_alpha W hS.disc, exists_false, false_or,
      strip_mem_range_loop_one_iff W hS.annulus_zero (p := (t, y)) hy] at hx
    rcases hx with (q | q) | q
    · exact absurd q hl
    · exact .inl q
    · exact .inr ((strip_mem_upper_iff W hS.straight (t, y)).1 (mem_iUnion.2 q))
  have hexcl : (∃ i : ℤ, t + i = 0) → (t, y) ∉ fibres n θ := by
    rintro ⟨i, hi⟩ ⟨i', k, hk, hk', hf⟩
    simp only at hf
    have t0 : 0 < θ k := h.zero ▸ h.apply_lt hk (hk'.trans (Nat.le_succ n))
    have t1 : θ k < 1 := (h.apply_le hk' (Nat.le_succ n)).trans_lt h.apply_last_lt_one
    have a1 : (0 : ℝ) < ((i' - i : ℤ) : ℝ) := by push_cast; linarith
    have a2 : ((i' - i : ℤ) : ℝ) < 1 := by push_cast; linarith
    norm_cast at a1 a2
    omega
  by_cases hout : y < 0 ∨ 1 / 2 < y
  · have e : stretchMap W n R θ (strip W (t, y)) = strip W (t, y) := by
      rcases hout with q | q
      · exact stretchMap_strip_of_neg W h ⟨hy.1, q⟩
      · refine stretchMap_of_notMem W h ?_
        rintro ⟨⟨u, z⟩, ⟨-, hz0, hz1⟩, q'⟩
        have := ((strip_eq_strip_iff W ⟨by linarith, by linarith⟩ hy).1 q').1
        simp only at this hz1
        linarith
    have hline : (t, y) ∈ lowerCurves n R θ ↔ ∃ i : ℤ, t + i = 0 := by
      rcases hout with q | q
      · exact h.mem_lowerCurves_of_outside (.inl q)
      · rw [h.mem_lowerCurves_iff_bump, or_iff_right fun q' => by
          linarith [(h.bump_mem (t - turned y)).2, h.top_mem.2], turned_of_ge q.le]
        exact ⟨fun ⟨i, e⟩ => ⟨i - 1, by push_cast; linarith⟩,
          fun ⟨i, e⟩ => ⟨i + 1, by push_cast; linarith⟩⟩
    rw [e, hS.strip_mem_curves (p := (t, y)) hy]
    refine ⟨hold.imp_left hline.2, hS.strip_notMem_range (p := (t, y)) hy ?_ fun q => absurd q hy0⟩
    by_cases q : ∃ i : ℤ, t + i = 0
    exacts [.inr (hexcl q), .inl fun q' => q (hline.1 q')]
  push Not at hout
  have hy' : 0 < y := lt_of_le_of_ne hout.1 (Ne.symm hy0)
  rcases hold with ⟨i, hi⟩ | ⟨i, k, hk, hk', hi⟩
  · have e := strip_add_int W (t, y) i
    simp only at e hi
    rw [← e, hi]
    obtain ⟨e, -⟩ := h.stretch_ends hy'.le
    rw [stretchMap_strip W h ⟨⟨le_rfl, zero_le_one⟩, hy'.le, by linarith [hout.2]⟩, e]
    have hr := h.foot_lt_raise (t := 0) le_rfl hy'
    have hr1 : raise n R θ 0 y < 1 := h.raise_lt_one le_rfl (by linarith [hout.2])
    rw [h.foot_zero] at hr
    set Y := raise n R θ 0 y
    have hY : Y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [h.lastH_nonneg], hr1.le⟩
    rw [hS.strip_mem_curves (p := (turned Y - 1, Y)) hY]
    refine ⟨.inl ⟨1, .inr (.inl (by simp))⟩, hS.strip_notMem_range (p := (turned Y - 1, Y)) hY
      (.inr ?_) fun q => absurd q (h.lastH_nonneg.trans_lt hr).ne'⟩
    rintro ⟨i', k, hk, hk', hf⟩
    simp only at hf
    have hn := h.lt_turned_of_lastH (hk.trans hk') hr
    have t0 : 0 < θ k := h.zero ▸ h.apply_lt hk (hk'.trans (Nat.le_succ n))
    have tn : θ k ≤ θ n := h.apply_le hk' (Nat.le_succ n)
    have t1 := h.apply_last_lt_one
    have := turned_le_one Y
    have a1 : (0 : ℝ) < i' := by linarith
    have a2 : (i' : ℝ) < 2 := by linarith
    norm_cast at a1 a2
    obtain rfl : i' = 1 := by omega
    push_cast at hf
    linarith
  · have e := strip_add_int W (t, y) i
    simp only at e hi
    rw [← e, hi]
    have h0 := h.mem_Icc (hk'.trans (Nat.le_succ n))
    rw [stretchMap_strip W h ⟨h0, hy'.le, by linarith [hout.2]⟩,
      h.stretch_apply hk hk' hy'.le]
    have hr := h.foot_lt_raise h0.1 hy'
    have hr1 : raise n R θ (θ k) y < 1 := h.raise_lt_one h0.1 (by linarith [hout.2])
    set Y := raise n R θ (θ k) y
    have hY : Y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(h.foot_mem h0.1).1], hr1.le⟩
    rw [hS.strip_mem_curves (p := (θ k, Y)) hY]
    refine ⟨.inr ⟨0, k, hk, hk', by simp⟩, hS.strip_notMem_range (p := (θ k, Y)) hY (.inl ?_)
      fun q => absurd q ((h.foot_mem h0.1).1.trans_lt hr).ne'⟩
    intro hlow
    obtain ⟨f, q, hq, ef⟩ := hS.mem_lowerCurves_fibre hk hk' hlow
    refine hr.not_ge (ef.trans_le ?_)
    rw [h.foot_apply hk hk']
    obtain ⟨hc, hc'⟩ := h.copyH_lt_nearH_lt_farH h0
    have hc0 := copyH_pos h0.1
    rcases hq.2 with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, hkR, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · rw [if_pos hkR]
    · rw [if_pos hkR]
      exact hc'.le

variable {η : ℝ} {r : Fin m → ℝ} {L : ℕ → ℂ → ℝ × ℝ}
  {c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ}
  (hC : IsCharts W c s hS.knots l η r L c')
include hC

/-- **The stretched old arcs.** -/
theorem hasArc_old {x : Fin m × ZMod 4} (hx : ¬IsLoopEnd s x) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (newEnd s R x) (newEnd s R (edge x)) := by
  classical
  have h := hS.knots
  obtain ⟨-, hne, hh⟩ := hS.code.2.2.2.2.2.1 x
  obtain ⟨H, hHc, hH0, hH1, hHon, ⟨e1, he1, hg1⟩, ⟨e2, he2, hg2⟩, hHoff⟩ := hh
  have hx' : ¬IsLoopEnd s (edge x) := fun q => hx (by
    have := isLoopEnd_edge s q
    rwa [s.edge_edge] at this)
  set sq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  set g₀ : ℝ × ℝ → M := fun p => H p.1 p.2
  set g₁ : ℝ × ℝ → M := fun p => H (1 - p.1) p.2
  have hflip : MapsTo (fun p : ℝ × ℝ => (1 - p.1, p.2)) sq sq := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) 1, H t u ∈ offCurves (C ∩ U) a b l :=
    fun t ht u hu => (hHoff u hu).2.2 t ht
  obtain ⟨δ, hδ, hδ1, hc0, hray, hcor⟩ := hS.exists_moved_end hC
    (show ContinuousOn g₀ _ from hHc) (p := x.1)
    (j := x.2) (jc := x.2) hx (.inl rfl) hH0 ⟨e1, he1, hg1⟩ (fun u hu => (hHoff u hu).1) hoff
  obtain ⟨δ', hδ', hδ1', hc1, hray', hcor'⟩ := hS.exists_moved_end hC
    (show ContinuousOn g₁ sq from
      hHc.comp (Continuous.continuousOn (by fun_prop :
        Continuous fun p : ℝ × ℝ => (1 - p.1, p.2))) hflip) (p := (edge x).1) (j := (edge x).2)
    (jc := (edge x).2 - 1) hx' (.inr rfl) (by simpa [g₁] using hH1)
    ⟨e2, he2, fun t ht => hg2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    (fun u hu => by
      simp only [g₁, sub_zero]
      exact (hHoff u hu).2.1)
    fun t ht u hu => hoff _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ u hu
  set q0 := newPoint (n := n) W pt R θ (newEnd s R x).1
  set q1 := newPoint (n := n) W pt R θ (newEnd s R (edge x)).1
  set ε := min δ δ' / 2
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ ∧ ε < δ' ∧ ε ≤ 1 := by
    have a1 := min_le_left δ δ'
    have a2 := min_le_right δ δ'
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ε] <;> linarith
  have hscale : MapsTo (fun p : ℝ × ℝ => (p.1, ε * p.2)) sq sq := fun p hp =>
    ⟨hp.1, mul_nonneg hε.le hp.2.1, (mul_le_of_le_one_right hε.le hp.2.2).trans hεδ.2.2⟩
  -- the interior is off the loop
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, H t 0 ∉ range (l 0) := by
    set K := ((⋃ i, range (a i)) ∪ range (l 1)) ∪ ⋃ j, range (b j)
    have hclosed : ∀ f : Circle → M, IsEmbedding f → IsClosed (range f) := fun f hf =>
      (isCompact_range hf.continuous).isClosed
    have hK : IsClosed K :=
      ((isClosed_iUnion_of_finite fun i => hclosed _ (hS.diagram.lower_isEmbedding.1 i).1).union
        (hclosed _ (hS.diagram.lower_isEmbedding.2 1).1)).union
        (isClosed_iUnion_of_finite fun j => hclosed _ (hS.diagram.upper_isEmbedding j).1)
    have hI : IsPreconnected ((fun t => H t 0) '' Ioo (0 : ℝ) 1) :=
      isPreconnected_Ioo.image _ (hHc.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ))
        (Continuous.continuousOn (by fun_prop))
        fun t ht => ⟨Ioo_subset_Icc_self ht, le_rfl, zero_le_one⟩)
    have hsub : (fun t => H t 0) '' Ioo (0 : ℝ) 1 ⊆ range (l 0) ∪ K := by
      rintro _ ⟨t, ht, rfl⟩
      rcases (hHon t ht).1 with (q | q) | q
      · exact .inr (.inl (.inl q))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 q
        fin_cases j
        exacts [.inl hj, .inr (.inl (.inr hj))]
      · exact .inr (.inr q)
    have hdisj : ((fun t => H t 0) '' Ioo (0 : ℝ) 1) ∩ (range (l 0) ∩ K) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨t, ht, rfl⟩, hl0, hK'⟩
      refine (hHon t ht).2 ((hS.code.1.2.2.2 _).2 ?_)
      rcases hK' with (q | q) | q
      · obtain ⟨i, hi⟩ := mem_iUnion.1 q
        exact absurd hl0 (disjoint_left.1 (hS.diagram.lower_disjoint.2.1 i 0) hi)
      · exact .inl (by simpa using hS.diagram.lower_disjoint.2.2.1.subset ⟨hl0, q⟩)
      · exact .inr ⟨.inr (mem_iUnion.2 ⟨0, hl0⟩), q⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hI _ _
      (hclosed _ (hS.diagram.lower_isEmbedding.2 0).1) hK hsub hdisj with q | q
    · exact absurd (q ⟨δ / 2, ⟨by linarith, by linarith⟩, rfl⟩)
        (hray (δ / 2) ⟨by linarith, by linarith⟩).1
    · intro t ht hl0
      exact eq_empty_iff_forall_notMem.1 hdisj _ ⟨⟨t, ht, rfl⟩, hl0, q ⟨t, ht, rfl⟩⟩
  have hgood : ∀ p ∈ sq, p ≠ (0, 0) → p ≠ (1, 0) → H p.1 p.2 ∈ (C ∩ U) \ range (l 0) := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩ h0 h1
    rcases hu.1.lt_or_eq with q | q
    · obtain ⟨q1', q2⟩ := hoff t ht u ⟨q, hu.2⟩
      exact ⟨q1', fun q3 => q2 (.inl (.inr (mem_iUnion.2 ⟨0, q3⟩)))⟩
    · simp only at q
      subst q
      have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne fun e => h0 (by simp only at e; rw [← e]),
        ht.2.lt_of_ne fun e => h1 (by simp only at e; rw [e])⟩
      exact ⟨hS.curves_subset (hHon t htI).1, hint t htI⟩
  set F : ℝ × ℝ → M := Function.update (Function.update (stretchMap W n R θ ∘ g₀) (0, 0) q0)
    (1, 0) q1
  have h01 : ((0, 0) : ℝ × ℝ) ≠ (1, 0) := by simp
  have hFc : ContinuousOn F sq := by
    intro p hp
    by_cases p0 : p = (0, 0)
    · subst p0
      refine hc0.congr_of_eventuallyEq ?_ (by simp only [F, Function.update_of_ne h01])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h01)] with p hp
      simp only [F, Function.update_of_ne (show p ≠ (1, 0) from hp)]
    by_cases p1 : p = (1, 0)
    · subst p1
      have hc := ContinuousWithinAt.comp (x := ((1, 0) : ℝ × ℝ))
        (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (by simpa only [sub_self] using hc1)
        (Continuous.continuousWithinAt (by fun_prop)) hflip
      refine hc.congr_of_eventuallyEq ?_ (by simp [F, q1])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h01.symm)]
        with p hp
      by_cases hp1 : p = (1, 0)
      · subst hp1
        simp [F, q1]
      · have : ((1 - p.1, p.2) : ℝ × ℝ) ≠ (0, 0) := fun e => hp1 (by
          obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
          exact Prod.ext (by simp at e1 ⊢; linarith) e2)
        simp only [F, Function.update_of_ne hp1, Function.update_of_ne (show p ≠ (0, 0) from hp),
          Function.comp_apply, Function.update_of_ne this, g₀, g₁, sub_sub_cancel]
    · have hT : ContinuousWithinAt (stretchMap W n R θ ∘ g₀) (sq \ {(0, 0), (1, 0)}) p :=
        ((continuousOn_stretchMap W h hS.annulus_zero).comp (hHc.mono sdiff_subset)
          fun z hz => hgood z hz.1 (fun e => hz.2 (.inl e)) fun e => hz.2 (.inr e)) p
          ⟨hp, by simp [p0, p1]⟩
      have hO : IsOpen (({(0, 0), (1, 0)} : Set (ℝ × ℝ))ᶜ) :=
        ((finite_singleton _).insert _).isClosed.isOpen_compl
      have hn : sq \ {(0, 0), (1, 0)} ∈ 𝓝[sq] p :=
        inter_mem_nhdsWithin _ (hO.mem_nhds (by simp [p0, p1]))
      refine ((hT.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq ?_ ?_)
      · filter_upwards [hn] with z hz
        simp only [F, Function.update_of_ne (show z ≠ (1, 0) from fun e => hz.2 (.inr e)),
          Function.update_of_ne (show z ≠ (0, 0) from fun e => hz.2 (.inl e))]
      · simp only [F, Function.update_of_ne p1, Function.update_of_ne p0]
  have hFeq : ∀ t u, (0 < u ∨ t ∈ Ioo (0 : ℝ) 1) → F (t, u) = stretchMap W n R θ (H t u) := by
    intro t u htu
    have n0 : ((t, u) : ℝ × ℝ) ≠ (0, 0) := fun e => by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      simp at htu
    have n1 : ((t, u) : ℝ × ℝ) ≠ (1, 0) := fun e => by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      simp at htu
    simp only [F, Function.update_of_ne n1, Function.update_of_ne n0]
    rfl
  refine ⟨fun t u => F (t, ε * u), hFc.comp (by fun_prop) hscale, ?_, ?_, fun t ht => ?_,
    ⟨δ, hδ, fun t ht => ?_⟩, ⟨δ', hδ', fun t ht => ?_⟩, fun u hu => ?_⟩
  · simp [F, q0]
  · simp [F, q1]
  · simp only [mul_zero]
    rw [hFeq t 0 (.inr ht)]
    exact hS.stretchMap_mem_curves (hHon t ht).1 (hint t ht) (hHon t ht).2
  · simp only [mul_zero]
    rw [hFeq t 0 (.inr ⟨ht.1, ht.2.trans_le hδ1⟩)]
    exact (hray t ht).2
  · simp only [mul_zero]
    rw [hFeq t 0 (.inr ⟨by linarith [ht.1], ht.2⟩)]
    obtain ⟨-, hr⟩ := hray' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [g₁] using hr
  · have hu' : 0 < ε * u := mul_pos hε hu.1
    have hu1 : ε * u ≤ ε := mul_le_of_le_one_right hε.le hu.2
    refine ⟨?_, ?_, fun t ht => ?_⟩ <;> dsimp only <;> rw [hFeq _ _ (.inl hu')]
    · simpa [g₀] using hcor (ε * u) ⟨hu', by linarith [hεδ.1]⟩
    · have := hcor' (ε * u) ⟨hu', by linarith [hεδ.2.1]⟩
      rw [sub_sub_cancel_left, ← sub_eq_add_neg] at this
      simpa [g₁] using this
    · exact mapsTo_stretchMap W h hS.straight hS.annulus_zero hS.disc
        (hoff t ht _ ⟨hu', by linarith [hεδ.2.2]⟩)

/-- The arcs on the short segments of a fibre. -/
theorem hasArc_short {k : ℕ} (hk : 1 ≤ k) :
    (k ≤ n → HasArc (C ∩ U)
        (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
        (newPoint (n := n) W pt R θ) c' (kept R (old n (s.pt k)), s.dir k + 1)
          (kept R (s.copy k), s.dir k + 3) ∧
      HasArc (C ∩ U)
        (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
        (newPoint (n := n) W pt R θ) c' (kept R (s.copy k), s.dir k + 3)
          (kept R (old n (s.pt k)), s.dir k + 1)) ∧
    (k ≤ R → (HasArc (C ∩ U)
        (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
        (newPoint (n := n) W pt R θ) c' (kept R (s.copy k), s.dir k + 1)
          (near s R k, s.dir k + 3) ∧
      HasArc (C ∩ U)
        (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
        (newPoint (n := n) W pt R θ) c' (near s R k, s.dir k + 3)
          (kept R (s.copy k), s.dir k + 1)) ∧
      HasArc (C ∩ U)
        (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
        (newPoint (n := n) W pt R θ) c' (near s R k, s.dir k + 1) (far s R k, s.dir k + 3) ∧
      HasArc (C ∩ U)
        (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
        (newPoint (n := n) W pt R θ) c' (far s R k, s.dir k + 3) (near s R k, s.dir k + 1)) := by
  have h := hS.knots
  have hη := hC.gap
  refine ⟨fun hkn => ?_, fun hkR => ?_⟩
  · refine hS.hasArc_fibre hC hk ⟨hkn, .inl ⟨rfl, rfl⟩⟩ ⟨hkn, .inr (.inl ⟨hk, rfl, rfl⟩)⟩
      fun t ht => ?_
    obtain ⟨⟨t0, t1⟩, -⟩ := hη.mem_Ioo_one h hk hkn ht
    exact ⟨le_rfl, copyH_pos t0.le, (copyH_lt_one t1.le).le,
      fun v hv => hη.loop_copy_free h ht hk hkn hv⟩
  · have hkn := hkR.trans h.le
    refine ⟨hS.hasArc_fibre hC hk ⟨hkn, .inr (.inl ⟨hk, rfl, rfl⟩)⟩
      ⟨hkn, .inr (.inr ⟨hk, hkR, .inr ⟨rfl, rfl⟩⟩)⟩ fun t ht => ?_,
      hS.hasArc_fibre hC hk ⟨hkn, .inr (.inr ⟨hk, hkR, .inr ⟨rfl, rfl⟩⟩)⟩
        ⟨hkn, .inr (.inr ⟨hk, hkR, .inl ⟨rfl, rfl⟩⟩)⟩ fun t ht => ?_⟩
    · obtain ⟨⟨t0, t1⟩, g1, g2, g3⟩ := hη.finger_gaps h hk hkR ht
      exact ⟨(copyH_pos t0.le).le, by linarith [hη.pos],
        by linarith [hη.pos, h.top_mem.2],
        fun v hv => hη.finger_free h ht hk hkR (.inl hv)⟩
    · obtain ⟨⟨t0, t1⟩, g1, g2, g3⟩ := hη.finger_gaps h hk hkR ht
      exact ⟨by linarith [copyH_pos t0.le, hη.pos], by linarith [hη.pos],
        by linarith [h.top_mem.2],
        fun v hv => hη.finger_free h ht hk hkR (.inr hv)⟩

/-- **The arcs of the new code.** -/
theorem hasArc_fingerEdge (d : Fin (m + n + (R + R)) × ZMod 4) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' d (fingerEdge s R d) := by
  have hR := hS.le
  rcases finger_end_cases s R hR d with ⟨e, he, rfl⟩ |
    ⟨k, h, h', rfl | rfl | rfl | rfl⟩ | ⟨k, h, rfl | rfl | rfl | rfl⟩ | ⟨h, rfl | rfl⟩
  · rw [fingerEdge_fingerEnd s R hR he]
    have hnc : ∀ (p : Fin m) (j : ZMod 4), ¬IsCrossed s R (old n p, j) := fun p j => by
      rintro ⟨h1, -⟩
      simp at h1
    rcases s.end_cases e with ⟨x, rfl⟩ | ⟨k, hk, hk', rfl⟩ | ⟨k, hk, hk', rfl⟩ | ⟨k, hk, rfl⟩ |
      ⟨k, hk, rfl⟩
    · rw [s.twistEdge_endImage]
      by_cases hx : IsLoopEnd s x
      swap
      · exact hS.hasArc_old hC hx
      have himg : ∀ y, IsLoopEnd s y →
          fingerEnd s R (s.endImage y) = (kept R (old n y.1), y.2) ∧
            s.endImage y = (old n y.1, y.2) := by
        rintro y ⟨k, hk, hy⟩
        have e : s.endImage y = (old n y.1, y.2) := by
          refine s.endImage_of_ne (fun q => ?_) fun i hi hi' q => ?_
          · rcases hy with rfl | rfl <;> obtain ⟨q1, q2⟩ := Prod.ext_iff.1 q <;>
              rcases s.dir_eq k hk with d | d <;> simp [d] at q2 <;> revert q2 <;> decide
          · rcases hy with rfl | rfl <;> obtain ⟨q1, q2⟩ := Prod.ext_iff.1 q <;>
              obtain rfl := s.pt_injOn (mem_Iic.2 hk) (mem_Iic.2 hi') q1
            exacts [TwistSite.self_ne_add _ (by decide) q2,
              TwistSite.add_ne_add_of_ne _ (by decide) q2]
        exact ⟨by rw [e, fingerEnd_of_not s R (hnc _ _)], e⟩
      rw [(himg x hx).1, (himg _ (isLoopEnd_edge s hx)).1]
      have hroot : ∀ y, (y = (s.pt n, s.dir n) ∨ y = (p₀, 0)) → x = y → R = 0 := by
        intro y hy hxy
        subst hxy
        by_contra hne
        refine he ⟨?_, Nat.one_le_iff_ne_zero.2 hne⟩
        rw [(himg x hx).2]
        exact hy.imp (fun q => by rw [q]) fun q => by rw [q]
      obtain ⟨k, hk, rfl | rfl⟩ := hx
      · rw [s.edge_pt k hk]
        rcases hk.lt_or_eq with q | rfl
        · exact (hS.hasArc_loop hC q).1
        · obtain rfl := hroot _ (.inl rfl) rfl
          rw [s.pt_succ_last, s.dir_succ_last, show (2 : ZMod 4) + 2 = 0 from rfl]
          have := (hS.hasArc_tip hC).1
          rwa [far_zero, farEnd_zero, near_zero, nearEnd_zero] at this
      · rcases Nat.eq_zero_or_pos k with rfl | hk1
        · obtain rfl := hroot (p₀, 0) (.inr rfl) (by rw [s.pt_zero, s.dir_zero]; rfl)
          have e : edge (s.pt 0, s.dir 0 + 2) = (s.pt n, s.dir n) := by
            rw [← s.edge_edge (s.pt n, s.dir n), s.edge_pt n le_rfl, s.pt_zero, s.dir_zero,
              s.pt_succ_last, s.dir_succ_last]
          rw [e]
          have := (hS.hasArc_tip hC).2
          rw [far_zero, farEnd_zero, near_zero, nearEnd_zero] at this
          simpa only [s.pt_zero, s.dir_zero, show (2 : ZMod 4) + 2 = 0 from rfl] using this
        · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
          rw [show edge (s.pt (i + 1), s.dir (i + 1) + 2) = (s.pt i, s.dir i) by
            rw [← s.edge_edge (s.pt i, s.dir i), s.edge_pt i (by omega)]]
          exact (hS.hasArc_loop hC hk).2
    · rw [s.twistEdge_pt hk hk', fingerEnd_of_not s R (hnc _ _), fingerEnd_of_not]
      · exact ((hS.hasArc_short hC hk).1 hk').1
      · rintro ⟨-, -, q⟩
        simp only [place_copy s hk hk'] at q
        exact TwistSite.add_ne_add_of_ne _ (by decide) q
    · rw [s.twistEdge_copy_three hk hk', fingerEnd_of_not, fingerEnd_of_not s R (hnc _ _)]
      · exact ((hS.hasArc_short hC hk).1 hk').2
      · rintro ⟨-, -, q⟩
        simp only [place_copy s hk hk'] at q
        exact TwistSite.add_ne_add_of_ne _ (by decide) q
    all_goals
      have hnf : ¬IsCrossed s R (s.copy k, s.fwd k) := by
        rintro ⟨h1, -, q⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · simp at h1
        · simp only [place_copy s hk1 hk.le, s.fwd_of_pos hk1] at q
          exact TwistSite.self_ne_add _ (by decide) q
      have hnb : ¬IsCrossed s R (s.copy (k + 1), s.dir (k + 1) + 2) := by
        rintro ⟨-, -, q⟩
        simp only [place_copy s (Nat.succ_pos k) hk] at q
        exact TwistSite.add_ne_add_of_ne _ (by decide) q
    · rw [s.twistEdge_copy_two hk, fingerEnd_of_not s R hnb, fingerEnd_of_not s R hnf]
      exact (hS.hasArc_copy hC hk).2
    · rw [s.twistEdge_fwd hk, fingerEnd_of_not s R hnb, fingerEnd_of_not s R hnf]
      exact (hS.hasArc_copy hC hk).1
  · rw [fingerEdge_crossed s R h h' hR]
    exact ((hS.hasArc_short hC h).2 h').1.1
  · rw [fingerEdge_near_three s R h h']
    exact ((hS.hasArc_short hC h).2 h').1.2
  · rw [fingerEdge_near_one s R h h']
    exact ((hS.hasArc_short hC h).2 h').2.1
  · rw [fingerEdge_far_three s R h h']
    exact ((hS.hasArc_short hC h).2 h').2.2
  · rw [fingerEdge_far_fwd s R h]
    exact (hS.hasArc_far hC h).1
  · rw [fingerEdge_far_two s R h]
    exact (hS.hasArc_far hC h).2
  · rw [fingerEdge_near_fwd s R hR h]
    exact (hS.hasArc_near hC h).2
  · rw [fingerEdge_near_two s R h]
    exact (hS.hasArc_near hC h).1
  · rw [fingerEdge_far_tip s R h]
    exact (hS.hasArc_tip hC).1
  · rw [fingerEdge_near_tip s R h]
    exact (hS.hasArc_tip hC).2

end IsSetting

end FloerTheory.BorderedUniqueness.FingerDrawing

end
