/-
The crossings and charts of a fingered twisted diagram as those of its code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Setting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Generators

/-!
# The crossings of the new code

The new points are distinct and are the crossings of the moved loops and α-circles with the upper
circles, with the curves named by the new code; the moved charts straighten the new curves there,
are coherently oriented, and the moved loops leave the extra point along the right ends.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.newPoint_spec`: the crossings.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.chart_spec`: the charts.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g m n : ℕ} {bd : Set M} {φ : ℝ × ℝ → M}
  {C U : Set M} {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M}
  {w : ℝ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {R : ℕ} {θ : ℕ → ℝ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w}

namespace IsHeight

variable {k : ℕ} {f : ℝ → ℝ} {q : Fin (m + n + (R + R))} (hq : IsHeight n s R θ k f q)
include hq

/-- Near a new crossing the new lower curves are its graph. -/
theorem mem_lowerCurves_iff (h : IsKnots n R θ) {η : ℝ} (hη : IsGap n R θ η) (hk : 1 ≤ k)
    {t v : ℝ} (ht : t ∈ Ioo (θ k - η) (θ k + η)) (hv : v ∈ Ioo (-η) η) :
    (t, v + f t) ∈ lowerCurves n R θ ↔ v = 0 := by
  rcases hq.2 with ⟨-, rfl⟩ | ⟨hk, -, rfl⟩ | ⟨hk, hk', ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · rw [add_zero, (hη.loop_near h hq.1 ht hv).1]
    exact or_iff_left fun e => absurd e.1 (by omega)
  · rw [add_comm]
    exact (hη.copy_sides h hk hq.1 ht hv).1
  · rw [add_comm]
    exact (hη.far_sides h hk hk' ht hv).1
  · rw [add_comm]
    exact (hη.near_sides h hk hk' ht hv).1

/-- The crossings over one crossing of the loop have different heights. -/
theorem eq_of_height_eq (h : IsKnots n R θ) {f' : ℝ → ℝ} {q' : Fin (m + n + (R + R))}
    (hq' : IsHeight n s R θ k f' q') (ev : f (θ k) = f' (θ k)) : q = q' := by
  obtain ⟨η, hη⟩ := h.exists_isGap
  have hmem : θ k ∈ Ioo (θ k - η) (θ k + η) := ⟨by linarith [hη.pos], by linarith [hη.pos]⟩
  have hc : 1 ≤ k → 0 < copyH (θ k) := fun hk =>
    copyH_pos (hη.mem_Ioo_one h hk hq.1 hmem).1.1.le
  have hf : 1 ≤ k → k ≤ R → copyH (θ k) < nearH n R θ (θ k) ∧
      nearH n R θ (θ k) < farH n R θ (θ k) := fun hk hk' => by
    obtain ⟨-, g1, g2, -⟩ := hη.finger_gaps h hk hk' hmem
    constructor <;> linarith [hη.pos]
  rcases hq.2 with ⟨rfl, rfl⟩ | ⟨hk, rfl, rfl⟩ | ⟨hk, hk', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases hq'.2 with ⟨rfl, rfl⟩ | ⟨hj, rfl, rfl⟩ | ⟨hj, hj', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  all_goals first
    | rfl
    | linarith [hc hj]
    | linarith [hc hk]
    | linarith [hc hk, hf hk hk']
    | linarith [hc hj, hf hj hj']

end IsHeight

namespace IsSetting

variable (hS : IsSetting W a b l pt c z₀ s up θ R)
include hS

theorem height_mem_strip {k : ℕ} {f : ℝ → ℝ} {q : Fin (m + n + (R + R))}
    (hq : IsHeight n s R θ k f q) :
    (θ k, f (θ k)).2 ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨η, hη⟩ := hS.knots.exists_isGap
  have := hq.range_mem hS.knots hη (t := θ k) ⟨by linarith [hη.pos], by linarith [hη.pos]⟩
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The new crossings are different. -/
theorem newPoint_injective : Function.Injective (newPoint (n := n) W pt R θ) := by
  intro q q' e
  rcases off_or_height (θ := θ) s hS.le q with ⟨p, rfl, hp⟩ | ⟨k, f, hq⟩ <;>
    rcases off_or_height (θ := θ) s hS.le q' with ⟨p', rfl, hp'⟩ | ⟨k', f', hq'⟩
  · rw [newPoint_old, newPoint_old] at e
    rw [hS.code.1.1 e]
  · rw [newPoint_old, hq'.newPoint_eq hS] at e
    exact absurd (e ▸ ⟨_, rfl⟩ : pt p ∈ range W.toFun) (hS.pt_notMem_range hp)
  · rw [newPoint_old, hq.newPoint_eq hS] at e
    exact absurd (e ▸ ⟨_, rfl⟩ : pt p' ∈ range W.toFun) (hS.pt_notMem_range hp')
  · have h := hS.knots
    rw [hq.newPoint_eq hS, hq'.newPoint_eq hS, strip_eq_strip_iff W (hS.height_mem_strip hq)
      (hS.height_mem_strip hq')] at e
    obtain ⟨ey, i, et⟩ := e
    simp only at ey et
    have hlt : ∀ j ≤ n, θ j < 1 := fun j hj =>
      (h.apply_le hj (Nat.le_succ n)).trans_lt h.apply_last_lt_one
    have a1 : (-1 : ℝ) < i := by
      linarith [hlt k' hq'.1, (h.mem_Icc (hq.1.trans (Nat.le_succ n))).1]
    have a2 : (i : ℝ) < 1 := by
      linarith [hlt k hq.1, (h.mem_Icc (hq'.1.trans (Nat.le_succ n))).1]
    norm_cast at a1 a2
    obtain rfl : i = 0 := by omega
    rw [Int.cast_zero, add_zero] at et
    obtain rfl : k = k' := h.strictMonoOn.injOn (mem_Iic.2 (hq.1.trans (Nat.le_succ n)))
      (mem_Iic.2 (hq'.1.trans (Nat.le_succ n))) et
    exact hq.eq_of_height_eq h hq' ey

theorem pushTwist_extra : movedLoops W hS.knots l 0 1 = pt p₀ := by
  have e : l 0 1 = strip W (0, 0) := by
    have := loop_zero_eq_strip W hS.annulus_zero 0
    simpa using this
  show pushTwist W hS.knots (l 0 1) = _
  rw [e, pushTwist_strip_middle, hS.knots.bump_zero, turned_of_le (by norm_num), add_zero, ← e,
    hS.code.1.2.1]

theorem height_mem_lower {k : ℕ} {f : ℝ → ℝ} {q : Fin (m + n + (R + R))}
    (hq : IsHeight n s R θ k f q) (hk : 1 ≤ k) :
    (θ k, f (θ k)) ∈ lowerCurves n R θ := by
  obtain ⟨η, hη⟩ := hS.knots.exists_isGap
  have := (hq.mem_lowerCurves_iff hS.knots hη hk (t := θ k) (v := 0)
    ⟨by linarith [hη.pos], by linarith [hη.pos]⟩ ⟨by linarith [hη.pos], hη.pos⟩).2 rfl
  rwa [zero_add] at this

omit [TopologicalSpace M] [T2Space M] hS in
theorem height_mem_fibre {k : ℕ} {f : ℝ → ℝ} {q : Fin (m + n + (R + R))}
    (hq : IsHeight n s R θ k f q) (hk : 1 ≤ k) :
    (θ k, f (θ k)) ∈ fibres n θ :=
  ⟨0, k, hk, hq.1, by simp⟩

/-- **The new crossings.** -/
theorem newPoint_spec :
    Function.Injective (newPoint (n := n) W pt R θ) ∧
      newPoint W pt R θ (kept R (old n p₀)) = movedLoops W hS.knots l 0 1 ∧
      newPoint W pt R θ (kept R (old n p₀)) ∉ (⋃ j, range (b j)) ∧
      ∀ y, y ∈ range (newPoint (n := n) W pt R θ) ↔ y = movedLoops W hS.knots l 0 1 ∨
        y ∈ ((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∩ ⋃ j, range (b j) := by
  have h := hS.knots
  obtain ⟨-, hp0, hB0, hrange⟩ := hS.code.1
  refine ⟨hS.newPoint_injective, by rw [newPoint_old, hS.pushTwist_extra],
    by rw [newPoint_old]; exact hB0, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    rcases off_or_height (θ := θ) s hS.le q with ⟨p, rfl, hp⟩ | ⟨k, f, hq⟩
    · rw [newPoint_old]
      have hW := hS.pt_notMem_range hp
      rcases (hrange _).1 ⟨p, rfl⟩ with e | ⟨hA, hB⟩
      · left
        rw [hS.pushTwist_extra, hp0, e]
      · refine .inr ⟨?_, hB⟩
        have hpS : pt p ∈ C ∩ U := by
          obtain ⟨-, hc0, -⟩ := hS.code.2.2.1 p
          exact hc0 ▸ ((c p).symm 0).2
        have hloop := mem_movedLoops_iff_of_notMem W h (l := l) hpS
          fun ⟨x, hx⟩ => hW (hx ▸ ⟨_, rfl⟩)
        simpa only [mem_union, mem_iUnion, hloop] using hA
    · rw [hq.newPoint_eq hS]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · left
        rcases hq.2 with ⟨-, rfl⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
        · rw [hS.pushTwist_extra, ← s.pt_zero, pt_eq_strip W hS.straight (Nat.zero_le n)]
        all_goals omega
      · refine .inr ⟨?_, ?_⟩
        · exact (strip_mem_lower_new_iff W h hS.annulus_zero hS.disc
            (hS.height_mem_strip hq)).2 (hS.height_mem_lower hq hk)
        · exact (strip_mem_upper_iff W hS.straight _).2 (height_mem_fibre hq hk)
  · rintro (rfl | ⟨hA, hB⟩)
    · exact ⟨kept R (old n p₀), by rw [newPoint_old, hS.pushTwist_extra]⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hB
    have hyS : y ∈ C ∩ U := hu ▸ (hS.diagram.upper_isEmbedding j).2 ⟨u, rfl⟩
    by_cases hys : y ∈ range (strip W)
    · obtain ⟨⟨t, x⟩, e⟩ := hys
      set v : ℝ := (projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) with hv_def
      have hv : v ∈ Icc (-1 : ℝ) 1 := Subtype.coe_prop _
      have e' : strip W (t, v) = y := by
        rw [← e, strip, strip]
        simp only [hv_def]
        rw [projIcc_of_mem _ hv]
      rw [← e'] at hA hB ⊢
      rw [strip_mem_upper_iff W hS.straight] at hB
      obtain ⟨i, k, hk, hk', hi⟩ := hB
      simp only at hi
      rw [← strip_add_int W (t, v) i] at hA ⊢
      simp only [hi] at hA ⊢
      rw [strip_mem_lower_new_iff W h hS.annulus_zero hS.disc (p := (θ k, v)) hv] at hA
      obtain ⟨f, q, hq, e2⟩ := hS.mem_lowerCurves_fibre hk hk' hA
      exact ⟨q, by rw [hq.newPoint_eq hS, e2]⟩
    · have hloop := mem_movedLoops_iff_of_notMem W h (l := l) hyS hys
      simp only [mem_union, mem_iUnion, hloop] at hA
      obtain ⟨p, rfl⟩ := (hrange y).2 (.inr ⟨by simpa only [mem_union, mem_iUnion] using hA, hB⟩)
      exact ⟨kept R (old n p), newPoint_old W p⟩

omit hS in
theorem fingerUp_eq (up : Fin m → Fin (g + 1)) {k : ℕ} {f : ℝ → ℝ}
    {q : Fin (m + n + (R + R))} (hq : IsHeight n s R θ k f q) :
    fingerUp s R up q = up (s.pt k) := by
  rw [fingerUp, TwistSite.twistUp]
  obtain ⟨hk, ⟨rfl, -⟩ | ⟨hk1, rfl, -⟩ | ⟨hk1, hk', ⟨rfl, -⟩ | ⟨rfl, -⟩⟩⟩ := hq
  · rw [fingerSite_kept, s.base_old]
  · rw [fingerSite_kept, s.base_copy hk1 hk]
  · rw [fingerSite_far s R hk1 hk', s.base_copy hk1 hk]
  · rw [fingerSite_near s R hk1 hk', s.base_copy hk1 hk]

/-- The curves through the new crossings. -/
theorem curves_spec (q : Fin (m + n + (R + R))) (hq : q ≠ kept R (old n p₀)) :
    (∃ u, Sum.elim a (movedLoops W hS.knots l) (fingerLow s R q) u = newPoint W pt R θ q) ∧
      ∃ u, b (fingerUp s R up q) u = newPoint W pt R θ q := by
  have h := hS.knots
  obtain ⟨η, hη⟩ := h.exists_isGap
  have hcurves := hS.code.2.1
  rcases off_or_height (θ := θ) s hS.le q with ⟨p, rfl, hp⟩ | ⟨k, f, hkf⟩
  · have hp0 : p ≠ p₀ := fun e => hq (e ▸ rfl)
    obtain ⟨⟨u, hu⟩, v, hv⟩ := hcurves p hp0
    rw [newPoint_old]
    refine ⟨⟨u, ?_⟩, v, ?_⟩
    · have hlow : fingerLow s R (kept R (old n p)) = low p := by simp [fingerLow, kept]
      rw [hlow]
      have hW := hS.pt_notMem_range hp
      rcases hl : low p with i | j <;> rw [hl] at hu
      · exact hu
      · show pushTwist W h (l j u) = pt p
        rw [← hu] at hW ⊢
        exact pushTwist_of_notMem W h hW
    · rwa [show fingerUp s R up (kept R (old n p)) = up p by
        simp [fingerUp, fingerSite, kept, TwistSite.twistUp]]
  · have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rcases hkf.2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd (by rw [e, s.pt_zero]) hq
        all_goals omega
      · exact hk
    have hy := hS.height_mem_strip hkf
    have hmem : θ k ∈ Ioo (θ k - η) (θ k + η) := ⟨by linarith [hη.pos], by linarith [hη.pos]⟩
    obtain ⟨⟨t0, t1⟩, -⟩ := hη.mem_Ioo_one h hk hkf.1 hmem
    rw [hkf.newPoint_eq hS]
    obtain ⟨hl0, hl1⟩ := strip_mem_image_loops_iff W h hS.annulus_zero hy
    rw [← range_movedLoops] at hl0 hl1
    refine ⟨?_, ?_⟩
    · have hlower := h.mem_lowerCurves_iff_bump.1 (hS.height_mem_lower hkf hk)
      obtain ⟨-, ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, hk', e⟩⟩ := id hkf
      · have hlow : fingerLow s R (kept R (old n (s.pt k))) = Sum.inr 0 := by
          simp [fingerLow_kept, (s.low_eq_zero_iff _ (s.pt_ne hk hkf.1)).2 ⟨k, hk, hkf.1, rfl⟩]
        rw [hlow]
        refine hl0.2 (hlower.resolve_right ?_)
        rintro ⟨i, hi⟩
        rw [turned_of_le (by norm_num)] at hi
        have a1 : (-1 : ℝ) < i := by linarith
        have a2 : (i : ℝ) < 0 := by linarith
        norm_cast at a1 a2
        omega
      · have hlow : fingerLow s R (kept R (s.copy k)) = Sum.inr 1 := by
          rw [fingerLow_kept, s.twistLow_copy hk hkf.1]
        rw [hlow]
        exact hl1.2 ⟨0, by simpa using ((turned_eq_iff ⟨t0, t1⟩).2 rfl).symm⟩
      · obtain ⟨-, g1, g2, -⟩ := hη.finger_gaps h hk hk' hmem
        have hlow : fingerLow s R q = Sum.inr 0 := by
          rcases e with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [fingerLow_far s R hk hk', fingerLow_near s R hk hk']
        have hne : f (θ k) ≠ copyH (θ k) := by
          rcases e with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith [hη.pos]
        rw [hlow]
        refine hl0.2 (hlower.resolve_right ?_)
        rintro ⟨i, hi⟩
        have b0 := turned_nonneg (f (θ k))
        have b1 := turned_le_one (f (θ k))
        have a1 : (-1 : ℝ) < i := by linarith
        have a2 : (i : ℝ) < 1 := by linarith
        norm_cast at a1 a2
        obtain rfl : i = 0 := by omega
        rw [Int.cast_zero, add_zero] at hi
        exact hne ((turned_eq_iff ⟨t0, t1⟩).1 hi.symm)
    · rw [fingerUp_eq up hkf]
      obtain ⟨-, v, hv⟩ := hcurves _ (s.pt_ne hk hkf.1)
      -- the fibre is connected
      set F := (fun y => strip W (θ k, y)) '' Icc (-1 : ℝ) 1 with hF
      have hFB : F ⊆ range (b (up (s.pt k))) ∪
          ⋃ j ∈ ({j | j ≠ up (s.pt k)} : Set (Fin (g + 1))), range (b j) := by
        rintro _ ⟨y, -, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 ((strip_mem_upper_iff W hS.straight (θ k, y)).2
          ⟨0, k, hk, hkf.1, by simp⟩)
        by_cases e : j = up (s.pt k)
        · exact .inl (e ▸ hj)
        · exact .inr (mem_iUnion₂.2 ⟨j, e, hj⟩)
      have hclosed : ∀ j, IsClosed (range (b j)) := fun j =>
        (isCompact_range (hS.diagram.upper_isEmbedding j).1.continuous).isClosed
      have hin := (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Icc.image
        (fun y => strip W (θ k, y)) ((continuous_strip W).comp (by fun_prop)).continuousOn))
        _ _ (hclosed _) ((Set.toFinite _).isClosed_biUnion fun j _ => hclosed j) hFB (by
          rw [eq_empty_iff_forall_notMem]
          rintro y ⟨-, hy1, hy2⟩
          obtain ⟨j, hj, hy2⟩ := mem_iUnion₂.1 hy2
          exact disjoint_left.1 (hS.diagram.upper_disjoint (Ne.symm hj)) hy1 hy2)
      have hbase : strip W (θ k, (0 : ℝ)) ∈ range (b (up (s.pt k))) :=
        ⟨v, hv.trans (pt_eq_strip W hS.straight hkf.1)⟩
      rcases hin with hin | hin
      · exact hin ⟨_, hy, rfl⟩
      · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 (hin ⟨0, by norm_num, rfl⟩)
        exact absurd hj' (disjoint_left.1 (hS.diagram.upper_disjoint (Ne.symm hj)) hbase)

variable {η : ℝ} {r : Fin m → ℝ} {L : ℕ → ℂ → ℝ × ℝ}
  {c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ}
  (hC : IsCharts W c s hS.knots l η r L c')
include hC

/-- **The new charts.** -/
theorem chart_spec (q : Fin (m + n + (R + R))) :
    (c' q).target = ball 0 1 ∧ (((c' q).symm 0 : ↥(C ∩ U)) : M) = newPoint W pt R θ q ∧
      ∀ x ∈ ball (0 : ℂ) 1,
        ((((c' q).symm x : ↥(C ∩ U)) : M) ∈
          (if q = kept R (old n p₀) then range (movedLoops W hS.knots l 0)
            else (⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ↔ x.im = 0) ∧
        ((((c' q).symm x : ↥(C ∩ U)) : M) ∈
          (if q = kept R (old n p₀) then range (movedLoops W hS.knots l 1)
            else ⋃ j, range (b j)) ↔ x.re = 0) ∧
        (q = kept R (old n p₀) → (((c' q).symm x : ↥(C ∩ U)) : M) ∈
          (⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j) → x.im = 0 ∨ x.re = 0) ∧
        (q = kept R (old n p₀) → (((c' q).symm x : ↥(C ∩ U)) : M) ∉ ⋃ j, range (b j)) := by
  have h := hS.knots
  obtain ⟨-, -, hch, -⟩ := hS.code
  rcases off_or_height (θ := θ) s hS.le q with ⟨p, rfl, hp⟩ | ⟨k, f, hkf⟩
  · have hp0 : p ≠ p₀ := fun e => hp 0 (Nat.zero_le n) (by rw [s.pt_zero, e])
    obtain ⟨htgt, hoff⟩ := hC.off p hp
    obtain ⟨hct, hc0, hax⟩ := hch p
    refine ⟨htgt, ?_, fun x hx => ?_⟩
    · rw [(hoff 0 (mem_ball_self one_pos)).1, mul_zero, newPoint_old, hc0]
    have hne : kept R (old n p) ≠ kept R (old n p₀) := fun e => hp0 (old_inj.1 (kept_inj.1 e))
    obtain ⟨e1, -, eloop⟩ := hoff x hx
    obtain ⟨r0, r1⟩ := hC.radius p
    have hrx : (r p : ℂ) * x ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
      exact (mul_lt_of_lt_one_right r0 (mem_ball_zero_iff.1 hx)).trans_le r1
    obtain ⟨a1, a2, -⟩ := hax _ hrx
    rw [if_neg hp0] at a1 a2
    rw [if_neg hne, if_neg hne]
    have hA : (((c' (kept R (old n p))).symm x : ↥(C ∩ U)) : M) ∈
        (⋃ i, range (a i)) ∪ (⋃ j, range (movedLoops W hS.knots l j)) ↔
        (((c' (kept R (old n p))).symm x : ↥(C ∩ U)) : M) ∈
          (⋃ i, range (a i)) ∪ ⋃ j, range (l j) := by
      simp only [mem_union, mem_iUnion, eloop]
    refine ⟨?_, ?_, fun e => absurd e hne, fun e => absurd e hne⟩
    · rw [hA, e1, a1]
      simp [r0.ne']
    · rw [e1, a2]
      simp [r0.ne']
  · obtain ⟨htgt, hsymm⟩ := hC.shifted k f q hkf
    have hF := hC.frame k hkf.1
    refine ⟨htgt, ?_, fun x hx => ?_⟩
    · rw [hsymm 0 (mem_ball_self one_pos), hF.apply_zero, hkf.newPoint_eq hS, zero_add]
    obtain ⟨hbt, hbv⟩ := hF.mapsTo hx
    simp only [zero_sub, zero_add] at hbv
    have hfm := hkf.range_mem h hC.gap hbt
    have hyI : (L k x).2 + f (L k x).1 ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hbv.1, hfm.1, hC.gap.le_height], by linarith [hbv.2, hfm.2, hC.gap.le_height]⟩
    rw [hsymm x hx]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨-, ⟨rfl, rfl⟩ | ⟨hk, -⟩ | ⟨hk, -⟩⟩ := hkf
      rotate_left
      · omega
      · omega
      rw [s.pt_zero, if_pos rfl, if_pos rfl]
      obtain ⟨hl, hbump, hcopy⟩ := hC.gap.loop_near h (Nat.zero_le n) hbt hbv
      obtain ⟨i0, i1⟩ := strip_mem_image_loops_iff W h hS.annulus_zero (p := ((L 0 x).1,
        (L 0 x).2 + 0)) hyI
      rw [← range_movedLoops] at i0 i1
      simp only [add_zero] at i0 i1 hyI ⊢
      have hre : (L 0 x).1 = 0 ↔ x.re = 0 := by
        have := hF.fst_eq_iff hx
        rwa [h.zero] at this
      refine ⟨?_, ?_, fun _ hA => ?_, fun _ hB => ?_⟩
      · rw [i0, hbump, hF.snd_eq_iff hx]
      · rw [i1, hcopy, hre, and_iff_right rfl]
      · rw [strip_mem_lower_new_iff W h hS.annulus_zero hS.disc (p := ((L 0 x).1, (L 0 x).2)) hyI,
          hl] at hA
        exact hA.imp (hF.snd_eq_iff hx).1 fun e => hre.1 e.2
      · rw [strip_mem_upper_iff W hS.straight,
          h.mem_fibres_iff_of_mem hC.gap (Nat.zero_le n) hbt] at hB
        exact absurd hB.1 (by omega)
    · have hne : q ≠ kept R (old n p₀) := fun e => by
        have h0 : IsHeight n s R θ 0 (fun _ => 0) q :=
          ⟨Nat.zero_le n, .inl ⟨by rw [e, s.pt_zero], rfl⟩⟩
        have := (hS.height_unique hkf h0).1
        omega
      rw [if_neg hne, if_neg hne]
      refine ⟨?_, ?_, fun e => absurd e hne, fun e => absurd e hne⟩
      · rw [strip_mem_lower_new_iff W h hS.annulus_zero hS.disc
          (p := ((L k x).1, (L k x).2 + f (L k x).1)) hyI,
          hkf.mem_lowerCurves_iff h hC.gap hk hbt hbv, hF.snd_eq_iff hx]
      · rw [strip_mem_upper_iff W hS.straight, h.mem_fibres_iff_of_mem hC.gap hkf.1 hbt,
          and_iff_right (show 1 ≤ k from hk), hF.fst_eq_iff hx]

/-- The new charts induce one orientation. -/
theorem areCoherentlyOriented : AreCoherentlyOriented c' := fun q q' => by
  obtain ⟨p, hp⟩ := hC.joined q
  obtain ⟨p', hp'⟩ := hC.joined q'
  obtain ⟨f, hf, hfi, hfe⟩ := hS.code.2.2.2.2.1 p p'
  exact ((hp.trans ((DiscsJoinedIn.of_family hf hfi).congr (fun z hz => (hfe z hz).1)
    fun z hz => (hfe z hz).2)).trans hp'.symm).exists_family

/-- The moved loops leave the extra point along the right ends. -/
theorem loops_start : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∃ ρ ∈ Ioo (0 : ℝ) 1, movedLoops W hS.knots l 0 (Circle.exp (2 * Real.pi * -t)) =
      (((c' (kept R (old n p₀))).symm (ρ : ℂ) : ↥(C ∩ U)) : M)) ∧
    ∃ ρ ∈ Ioo (0 : ℝ) 1, movedLoops W hS.knots l 1 (Circle.exp (2 * Real.pi * -t)) =
      (((c' (kept R (old n p₀))).symm (ρ * Complex.I) : ↥(C ∩ U)) : M) := by
  have h := hS.knots
  have hkf : IsHeight n s R θ 0 (fun _ => 0) (kept R (old n p₀)) :=
    ⟨Nat.zero_le n, .inl ⟨by rw [s.pt_zero], rfl⟩⟩
  obtain ⟨-, hsymm⟩ := hC.shifted 0 _ _ hkf
  have hF := hC.frame 0 (Nat.zero_le n)
  obtain ⟨δ, hδ, hδL⟩ := Metric.mem_nhds_iff.1 hF.image_mem_nhds
  have hw := W.width.1
  obtain ⟨hw0, h1, -, -, -, -, h6, -⟩ := h.margins
  have hη0 := hC.gap.pos
  refine ⟨min (min δ η) (w * min δ η), lt_min (lt_min hδ hη0) (mul_pos hw (lt_min hδ hη0)),
    fun t ht => ?_⟩
  have ht1 : t < δ ∧ t < η := lt_min_iff.1 (ht.2.trans_le (min_le_left _ _))
  constructor
  · obtain ⟨x, hx, hLx⟩ := hδL (show ((-t, 0) : ℝ × ℝ) ∈ ball (θ 0, (0 : ℝ)) δ by
      simp [h.zero, Prod.dist_eq, abs_of_pos ht.1, ht1.1, hδ])
    obtain ⟨ρ, hρ, hxe⟩ := (hF.exists_mul_I_pow_iff 2 hx).2 (by
      rw [hLx, h.zero]
      simp [ray, ht.1, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide])
    refine ⟨ρ, hρ, ?_⟩
    have hxe' : x = (ρ : ℂ) := by
      rw [hxe, s.dir_zero, show (2 : ZMod 4) + 2 = 0 from rfl]
      simp
    show pushTwist W h (l 0 _) = _
    have hb : bump n R θ (-t) = 0 := by
      rw [← bump_add_int (-t) 1]
      refine h.bump_of_le ⟨?_, ?_⟩ ?_
      · push_cast
        linarith [hC.gap.le_height]
      · push_cast
        linarith [ht.1]
      · push_cast
        linarith [le_abs_self (-t + 1 - root n θ), hC.gap.le_width,
          h.margins.2.2.1]
    rw [loop_zero_eq_strip W hS.annulus_zero, pushTwist_strip_middle, hb,
      turned_of_le (by norm_num), add_zero, ← hxe', hsymm x hx, hLx]
    simp
  · have ht2 : t / w < δ ∧ t / w < η := lt_min_iff.1 (by
      rw [div_lt_iff₀ hw, mul_comm]
      exact ht.2.trans_le (min_le_right _ _))
    obtain ⟨x, hx, hLx⟩ := hδL (show ((0, -(t / w)) : ℝ × ℝ) ∈ ball (θ 0, (0 : ℝ)) δ by
      simp [h.zero, Prod.dist_eq, abs_of_pos ht.1, abs_of_pos hw,
        ht2.1, hδ])
    obtain ⟨ρ, hρ, hxe⟩ := (hF.exists_mul_I_pow_iff 3 hx).2 (by
      rw [hLx, h.zero]
      simp [ray, div_pos ht.1 hw, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide])
    refine ⟨ρ, hρ, ?_⟩
    have hxe' : x = (ρ : ℂ) * Complex.I := by
      rw [hxe, s.dir_zero, show (2 : ZMod 4) + 3 = 1 from rfl]
      simp [show (1 : ZMod 4).val = 1 from rfl]
    show pushTwist W h (l 1 _) = _
    have hyI : -(t / w) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hC.gap.le_height], by linarith [div_pos ht.1 hw]⟩
    have hpt : l 1 (Circle.exp (2 * Real.pi * -t)) = strip W (0, -(t / w)) := by
      rw [← hS.annulus_zero, strip_of_mem W hyI, W.meet_one]
      refine ⟨by simp, rfl, ?_⟩
      simp only [mul_neg, mul_div_cancel₀ _ hw.ne']
    rw [hpt, pushTwist_strip_fibre W h hyI,
      turned_of_le (by linarith [div_pos ht.1 hw]), ← hxe', hsymm x hx, hLx, add_zero]

end IsSetting

end FloerTheory.BorderedUniqueness.FingerDrawing

end
