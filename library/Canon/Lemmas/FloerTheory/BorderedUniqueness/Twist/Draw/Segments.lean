/-
The arcs of a fingered twisted diagram in its collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Arcs

/-!
# The segments in the strip

The new arcs in the collar are pieces of the spine of the finger between neighbouring marks, of the
loop, of the copy, and of the fibres between neighbouring new crossings.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.hasArc_far`, `hasArc_near`, `hasArc_tip`:
  the finger.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.hasArc_loop`, `hasArc_copy`: the loops.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.hasArc_fibre`: along the fibres.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

theorem SameSign.mem_exitSet_one {c U V : ℝ} (hV : 0 < V) (hU : SameSign (-c) U) :
    (U, V) ∈ exitSet 1 c := by
  obtain ⟨a, b, e⟩ := hU
  rcases lt_trichotomy c 0 with q | q | q
  · simp [exitSet, q.ne, q.not_gt, quarter, hV, a (neg_pos.2 q)]
  · simp [exitSet, q, ray, hV, e (by simp [q]), show (1 : ZMod 4) ≠ 0 by decide]
  · simp [exitSet, q.ne', q, quarter, hV, b (neg_neg_iff_pos.2 q),
      show (1 : ZMod 4) ≠ 0 by decide]

theorem SameSign.mem_exitSet_three {c U V : ℝ} (hV : V < 0) (hU : SameSign c U) :
    (U, V) ∈ exitSet 3 c := by
  obtain ⟨a, b, e⟩ := hU
  rcases lt_trichotomy c 0 with q | q | q
  · simp [exitSet, q.ne, q.not_gt, quarter, hV, b q, show (3 : ZMod 4) - 1 = 2 from rfl,
      show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
  · simp [exitSet, q, ray, hV, e q, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  · simp [exitSet, q.ne', q, quarter, hV, a q, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]

theorem SameSign.refl (e : ℝ) : SameSign e e :=
  ⟨id, id, id⟩

variable {n R : ℕ} {θ : ℕ → ℝ}

namespace IsKnots

variable (h : IsKnots n R θ)
include h

omit h in
theorem add_int_mem_lowerCurves {t y : ℝ} (i : ℤ) (hl : (t, y) ∈ lowerCurves n R θ) :
    (t + i, y) ∈ lowerCurves n R θ := by
  obtain ⟨j, hj⟩ := hl
  exact ⟨j - i, by simpa [add_assoc] using hj⟩

variable {e τ : ℝ} (he : |e| ≤ width n R θ / 4) (hτ : τ ∈ Icc (0 : ℝ) 1)
include he hτ

/-- Beyond the `k`th mark a parallel of the spine is right of the fibre. -/
theorem spine_above {k : ℕ} (hk : k ≤ R)
    (hf : farMark n R θ k + 3 * |e| ≤ τ ∧ farMark n R θ k < τ)
    (hn : τ + 3 * |e| ≤ nearMark n R θ k ∧ τ < nearMark n R θ k) :
    if k = 0 then θ n < (spine n R θ e τ).1 else 1 + θ k < (spine n R θ e τ).1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [if_pos rfl]
    have hpos : 0 < τ := by
      simpa [farMark] using hf.2
    linarith [(h.spine_sub_turned_mem he hτ).2.1 hpos, turned_nonneg (spineY n R θ e τ)]
  · rw [if_neg (by omega)]
    exact h.lt_spine_of_inner hk1 hk he hτ hf hn

/-- A parallel between neighbouring marks is on no fibre. -/
theorem spine_notMem_fibres {k : ℕ} (hk : k ≤ R)
    (hf : farMark n R θ k + 3 * |e| ≤ τ ∧ farMark n R θ k < τ)
    (hn : τ + 3 * |e| ≤ nearMark n R θ k ∧ τ < nearMark n R θ k)
    (ho : k = R ∨ k < R ∧ (τ + 3 * |e| ≤ farMark n R θ (k + 1) ∧ τ < farMark n R θ (k + 1) ∨
      nearMark n R θ (k + 1) + 3 * |e| ≤ τ ∧ nearMark n R θ (k + 1) < τ)) :
    spine n R θ e τ ∉ fibres n θ := by
  have hlow := h.spine_above he hτ hk hf hn
  have hup : (spine n R θ e τ).1 < 1 + θ (k + 1) := by
    rcases ho with rfl | ⟨hlt, ho⟩
    · exact h.spine_lt_tip he hτ
    · exact h.spine_lt_of_outer (Nat.succ_pos k) hlt he hτ ho
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [if_pos rfl] at hlow
    exact h.notMem_fibres 0 (t := (spine n R θ e τ).1) (y := (spine n R θ e τ).2)
      (.inr ⟨by simpa using hlow, by simpa using hup⟩)
  · rw [if_neg (by omega)] at hlow
    exact h.notMem_fibres (-1) (t := (spine n R θ e τ).1) (y := (spine n R θ e τ).2)
      (.inl ⟨k, hk.trans h.le, by simp; linarith, by simp; linarith⟩)

omit he hτ

/-- The order of the marks. -/
theorem mark_order {k : ℕ} (hk : k ≤ R) :
    0 ≤ farMark n R θ k ∧ farMark n R θ k ≤ 2 / 5 ∧ 3 / 5 ≤ nearMark n R θ k ∧
      nearMark n R θ k ≤ 1 ∧ (k < R → farMark n R θ k < farMark n R θ (k + 1) ∧
        nearMark n R θ (k + 1) < nearMark n R θ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [farMark, nearMark, if_true]
    refine ⟨le_rfl, by norm_num, by norm_num, le_rfl, fun hR => ?_⟩
    obtain ⟨a, b, -⟩ := h.mark_spec (k := 1) le_rfl hR
    simp only [farMark, nearMark, one_ne_zero, if_false, zero_add] at a b ⊢
    constructor <;> linarith [a.1, b.2]
  obtain ⟨a, b, e1, e2⟩ := h.mark_spec hk1 hk
  refine ⟨by linarith [a.1], a.2.le, b.1.le, by linarith [b.2], fun hlt => ?_⟩
  obtain ⟨-, -, e3, e4⟩ := h.mark_spec (k := k + 1) (Nat.succ_pos k) hlt
  have hθ := h.apply_lt (Nat.lt_succ_self k) (Nat.succ_le_succ (hk.trans h.le))
  have hfar : farH n R θ (θ k) < farH n R θ (θ (k + 1)) :=
    div_lt_div_of_pos_right (by linarith) (by linarith [h.lean_pos])
  have hnear : nearH n R θ (θ k) < nearH n R θ (θ (k + 1)) :=
    div_lt_div_of_pos_right (by linarith) (by linarith [h.lean_lt_one])
  rw [← e1, ← e3] at hfar
  rw [← e2, ← e4] at hnear
  have hT : 0 < top n R θ := by linarith [h.top_mem.1]
  constructor <;> nlinarith

end IsKnots

namespace IsGap

variable {η : ℝ} (hη : IsGap n R θ η) (h : IsKnots n R θ) {k : ℕ} {t y : ℝ}
  (ht : t ∈ Ioo (θ k - η) (θ k + η))
include hη h ht

/-- Between the loop and the copy. -/
theorem loop_copy_free (hk : 1 ≤ k) (hk' : k ≤ n) (hy : y ∈ Ioo 0 (copyH t)) :
    (t, y) ∉ lowerCurves n R θ := by
  obtain ⟨⟨t0, t1⟩, tn⟩ := hη.mem_Ioo_one h hk hk' ht
  obtain ⟨hw, h1, -⟩ := h.margins
  have hρ : turned y < t := by
    by_contra! hc
    rcases hc.lt_or_eq with q | q
    · linarith [hy.2, (lt_turned_iff ⟨t0.le, t1⟩).1 q]
    · linarith [hy.2, (turned_eq_iff ⟨t0, t1⟩).1 q.symm]
  have hwin : (t, y) ∈ window := ⟨hy.1, hρ, show t < 1 + turned y by linarith [turned_nonneg y]⟩
  refine fun hl => h.notMem_raisedFinger (.inr (.inl ?_)) ((h.mem_lowerCurves_window hwin).1 hl)
  have := mul_nonneg h.lean_pos.le hy.1.le
  unfold farT
  linarith [turned_nonneg y, hη.le_width, hη.pos]

/-- Between the copy and the near side, and between the two sides. -/
theorem finger_free (hk : 1 ≤ k) (hk' : k ≤ R)
    (hy : y ∈ Ioo (copyH t) (nearH n R θ t) ∨ y ∈ Ioo (nearH n R θ t) (farH n R θ t)) :
    (t, y) ∉ lowerCurves n R θ := by
  obtain ⟨⟨t0, t1⟩, g1, g2, g3⟩ := hη.finger_gaps h hk hk' ht
  have hI : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1.le⟩
  have hT := h.top_mem.2
  have hp := hη.pos
  have hc : copyH t < y := by rcases hy with q | q <;> linarith [q.1]
  have hy2 : y ≤ 1 / 2 := by rcases hy with q | q <;> linarith [q.2]
  have hy0 : 0 < y := (copyH_pos t0.le).trans hc
  have hwin : (t + 1, y) ∈ window := ⟨hy0, show turned y < t + 1 by linarith [turned_le_one y],
    show t + 1 < 1 + turned y by linarith [(lt_turned_iff ⟨t0.le, t1⟩).2 hc]⟩
  intro hl
  have hl' := IsKnots.add_int_mem_lowerCurves 1 hl
  rw [Int.cast_one] at hl'
  refine absurd ((h.mem_lowerCurves_window hwin).1 hl') ?_
  rcases hy with q | q
  · exact h.notMem_raisedFinger (.inr (.inr (h.nearT_lt_of_lt_nearH hI hy0.le hy2 q.2)))
  · exact IsKnots.notMem_raisedFinger_inside (by linarith [q.2])
      (h.farT_lt_of_lt_farH hI hy2 q.2) (h.lt_nearT_of_nearH_lt hI hy2 q.1)

end IsGap

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g m : ℕ} {bd : Set M} {φ : ℝ × ℝ → M}
  {C U : Set M} {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M}
  {w : ℝ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w}

namespace IsSetting

variable (hS : IsSetting W a b l pt c z₀ s up θ R) {η : ℝ} {r : Fin m → ℝ}
  {L : ℕ → ℂ → ℝ × ℝ} {c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ}
  (hC : IsCharts W c s hS.knots l η r L c')
include hS hC

/-- Arcs along the spine. -/
theorem hasArc_spine {x y : ℝ} (hxy : x < y) (hx0 : 0 ≤ x) (hy1 : y ≤ 1) {k k' : ℕ}
    {f f' : ℝ → ℝ} {q q' : Fin (m + n + (R + R))} {i i' : ℤ} {j j' : ZMod 4}
    (hq : IsHeight n s R θ k f q) (hq' : IsHeight n s R θ k' f' q')
    (hx : IsExit n R θ x 1 k f i j) (hy : IsExit n R θ y (-1) k' f' i' j')
    (hclear : ∀ e τ : ℝ, |e| ≤ width n R θ / 4 → x + 3 * |e| ≤ τ → x < τ → τ + 3 * |e| ≤ y →
      τ < y → spine n R θ e τ ∉ fibres n θ) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (q, s.dir k + j) (q', s.dir k' + j') ∧
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (q', s.dir k' + j') (q, s.dir k + j) := by
  have h := hS.knots
  obtain ⟨hx, δ, hδ, hδw, hex⟩ := hx
  obtain ⟨hy, δ', hδ', -, hey⟩ := hy
  have hw := h.margins.1
  have h00 : |(0 : ℝ)| ≤ width n R θ / 4 := by rw [abs_zero]; linarith
  refine hS.hasArc_pair hC (F := spine n R θ) continuous_spine hxy (lt_min hδ hδ') hq hq' hx hy
    (fun e τ he hτ => ?_) (fun τ hτ => ?_) (fun e τ hne he h1 h2 => ?_)
    (fun e τ he h1 h2 h3 => ?_) fun e τ he h1 h2 h3 => ?_
  · obtain ⟨-, a, b⟩ := h.spineY_mem ((he.trans (min_le_left _ _)).trans hδw)
      ⟨hx0.trans hτ.1, hτ.2.trans hy1⟩
    exact ⟨by linarith [show (spine n R θ e τ).2 = spineY n R θ e τ from rfl],
      by linarith [show (spine n R θ e τ).2 = spineY n R θ e τ from rfl]⟩
  · have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hx0.trans hτ.1.le, hτ.2.le.trans hy1⟩
    refine ⟨.inl (h.spine_zero_mem hτI), .inr (hclear 0 τ h00 (by simpa using hτ.1.le) hτ.1
      (by simpa using hτ.2.le) hτ.2), fun e0 i hi => ?_⟩
    obtain ⟨-, a, b, -⟩ := h.spine_sub_turned_mem h00 hτI
    have a := a (hx0.trans_lt hτ.1)
    have b := b (hτ.2.trans_le hy1)
    rw [show spineY n R θ 0 τ = 0 from e0, turned_of_le (by norm_num), sub_zero] at a b
    have hn := (h.mem_Icc (Nat.le_succ n)).1
    have a1 : (-1 : ℝ) < i := by linarith
    have a2 : (i : ℝ) < 0 := by linarith
    norm_cast at a1 a2
    omega
  · have he' := (he.trans (min_le_left _ _)).trans hδw
    have hp := abs_pos.2 hne
    exact h.spine_free he' ⟨by linarith, by linarith⟩ hne (by linarith) (by linarith)
      (hclear e τ he' h1 (by linarith) h2 (by linarith))
  · simpa using hex e τ (he.trans (min_le_left _ _)) (by linarith) (by linarith)
      (by linarith [min_le_left δ δ'])
  · simpa using hey e τ (he.trans (min_le_right _ _)) (by linarith) (by linarith)
      (by linarith [min_le_right δ δ'])

omit hC in
/-- The exits at the root ends of the sides. -/
theorem exists_exit {k : ℕ} (hk : k ≤ R) :
    (∃ j₁ f₁ i₁ j, IsHeight n s R θ j₁ f₁ (far s R k) ∧ farEnd s k = s.dir j₁ + j ∧
      IsExit n R θ (farMark n R θ k) 1 j₁ f₁ i₁ j) ∧
    ∃ j₁ f₁ i₁ j, IsHeight n s R θ j₁ f₁ (near s R k) ∧ nearEnd s k = s.dir j₁ + j ∧
      IsExit n R θ (nearMark n R θ k) (-1) j₁ f₁ i₁ j := by
  have h := hS.knots
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · obtain ⟨e1, e2⟩ := h.exit_ends
    rw [show farMark n R θ 0 = 0 from if_pos rfl, show nearMark n R θ 0 = 1 from if_pos rfl]
    refine ⟨⟨n, _, 0, 0, ⟨le_rfl, .inl ⟨far_zero s R, rfl⟩⟩, by simp, e1⟩,
      ⟨0, _, 1, 2, ⟨Nat.zero_le n, .inl ⟨?_, rfl⟩⟩, ?_, e2⟩⟩
    · rw [near_zero, s.pt_zero]
    · rw [nearEnd_zero, s.dir_zero]
      rfl
  · refine ⟨⟨k, _, 1, 0, ⟨hk.trans h.le, .inr (.inr ⟨hk1, hk, .inl ⟨rfl, rfl⟩⟩)⟩,
      by rw [farEnd_of_pos s hk1, add_zero], (h.exit_farMark hk1 hk).1⟩,
      ⟨k, _, 1, 0, ⟨hk.trans h.le, .inr (.inr ⟨hk1, hk, .inr ⟨rfl, rfl⟩⟩)⟩,
      by rw [nearEnd_of_pos s hk1, add_zero], (h.exit_nearMark hk1 hk).2⟩⟩

/-- The sides of the finger. -/
theorem hasArc_far {k : ℕ} (hk : k < R) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (far s R k, farEnd s k)
        (far s R (k + 1), s.dir (k + 1) + 2) ∧
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (far s R (k + 1), s.dir (k + 1) + 2)
        (far s R k, farEnd s k) := by
  have h := hS.knots
  obtain ⟨⟨j₁, f₁, i₁, j, hq, he, hx⟩, -⟩ := hS.exists_exit hk.le
  rw [he]
  obtain ⟨a0, -, c0, -, o⟩ := h.mark_order hk.le
  obtain ⟨-, b1, -⟩ := h.mark_order (k := k + 1) hk
  refine hS.hasArc_spine hC (o hk).1 a0 (b1.trans (by norm_num)) hq
    ⟨(Nat.succ_le_of_lt hk).trans h.le, .inr (.inr ⟨Nat.succ_pos k, hk, .inl ⟨rfl, rfl⟩⟩)⟩ hx
    (h.exit_farMark (Nat.succ_pos k) hk).2 fun e τ he' u1 u2 u3 u4 => ?_
  have := abs_nonneg e
  have hw1 : width n R θ ≤ 1 / 16 := by
    linarith [h.margins.2.1, h.margins.2.2.1, h.margins.2.2.2.2.2.2.1]
  exact h.spine_notMem_fibres he' ⟨by linarith, by linarith⟩ hk.le ⟨u1, u2⟩
    ⟨by linarith, by linarith⟩ (.inr ⟨hk, .inl ⟨u3, u4⟩⟩)

theorem hasArc_near {k : ℕ} (hk : k < R) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (near s R (k + 1), s.dir (k + 1) + 2)
        (near s R k, nearEnd s k) ∧
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (near s R k, nearEnd s k)
        (near s R (k + 1), s.dir (k + 1) + 2) := by
  have h := hS.knots
  obtain ⟨-, ⟨j₁, f₁, i₁, j, hq, he, hy⟩⟩ := hS.exists_exit hk.le
  rw [he]
  obtain ⟨-, b0, -, d0, o⟩ := h.mark_order hk.le
  obtain ⟨-, -, c1, -⟩ := h.mark_order (k := k + 1) hk
  refine hS.hasArc_spine hC (o hk).2 (le_trans (by norm_num) c1) d0
    ⟨(Nat.succ_le_of_lt hk).trans h.le, .inr (.inr ⟨Nat.succ_pos k, hk, .inr ⟨rfl, rfl⟩⟩)⟩ hq
    (h.exit_nearMark (Nat.succ_pos k) hk).1 hy fun e τ he' u1 u2 u3 u4 => ?_
  have := abs_nonneg e
  have hw1 : width n R θ ≤ 1 / 16 := by
    linarith [h.margins.2.1, h.margins.2.2.1, h.margins.2.2.2.2.2.2.1]
  exact h.spine_notMem_fibres he' ⟨by linarith, by linarith⟩ hk.le ⟨by linarith, by linarith⟩
    ⟨u3, u4⟩ (.inr ⟨hk, .inr ⟨u1, u2⟩⟩)

/-- The tip, and with no crossing passed the whole finger. -/
theorem hasArc_tip :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (far s R R, farEnd s R) (near s R R, nearEnd s R) ∧
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (near s R R, nearEnd s R) (far s R R, farEnd s R) := by
  have h := hS.knots
  obtain ⟨⟨j₁, f₁, i₁, j, hq, he, hx⟩, ⟨j₂, f₂, i₂, j', hq', he', hy⟩⟩ :=
    hS.exists_exit (le_refl R)
  rw [he, he']
  obtain ⟨a0, b0, c0, d0, -⟩ := h.mark_order (le_refl R)
  exact hS.hasArc_spine hC (by linarith) a0 d0 hq hq' hx hy fun e τ hw u1 u2 u3 u4 =>
    h.spine_notMem_fibres hw ⟨by linarith [abs_nonneg e], by linarith [abs_nonneg e]⟩ le_rfl
      ⟨u1, u2⟩ ⟨u3, u4⟩ (.inl rfl)

/-- The loop below its last crossing. -/
theorem hasArc_loop {k : ℕ} (hk : k < n) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (kept R (old n (s.pt k)), s.dir k)
        (kept R (old n (s.pt (k + 1))), s.dir (k + 1) + 2) ∧
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (kept R (old n (s.pt (k + 1))), s.dir (k + 1) + 2)
        (kept R (old n (s.pt k)), s.dir k) := by
  have h := hS.knots
  obtain ⟨hw, m1, m2, -, -, -, m6, -⟩ := h.margins
  have h0 := (h.mem_Icc (hk.le.trans (Nat.le_succ n))).1
  have hn1 := h.apply_le hk (Nat.le_succ n)
  have key := hS.hasArc_pair hC (F := fun e τ => ((τ, e) : ℝ × ℝ)) (by fun_prop)
    (h.apply_lt (Nat.lt_succ_self k) (Nat.succ_le_succ hk.le)) (δ := width n R θ) hw
    (q := kept R (old n (s.pt k))) (q' := kept R (old n (s.pt (k + 1))))
    (i := 0) (i' := 0) (j := 0) (j' := 2) (k := k) (k' := k + 1) (f := fun _ => 0)
    (f' := fun _ => 0) ⟨hk.le, .inl ⟨rfl, rfl⟩⟩ ⟨hk, .inl ⟨rfl, rfl⟩⟩ (by simp) (by simp)
    (fun e τ he _ => ⟨by linarith [neg_abs_le e], by linarith [le_abs_self e]⟩) ?_ ?_ ?_ ?_
  · rwa [add_zero] at key
  · intro τ hτ
    refine ⟨.inl ⟨1, .inl ⟨rfl, ?_, ?_⟩⟩, .inr (h.notMem_fibres 0
      (.inl ⟨k, hk.le, by simpa using hτ⟩)), fun _ i hi => ?_⟩
    · simp only [Int.cast_one]
      linarith [hτ.1]
    · simp only [Int.cast_one]
      linarith [hτ.2]
    · simp only at hi
      have a1 : (-1 : ℝ) < i := by linarith [hτ.2]
      have a2 : (i : ℝ) < 0 := by linarith [hτ.1]
      norm_cast at a1 a2
      omega
  · intro e τ hne he h1 h2
    have hp := abs_pos.2 hne
    refine ⟨?_, h.notMem_fibres 0 (.inl ⟨k, hk.le, by simp; linarith, by simp; linarith⟩)⟩
    rcases lt_or_gt_of_ne hne with q | q
    · intro hl
      rw [h.mem_lowerCurves_of_outside (.inl q)] at hl
      obtain ⟨i, hi⟩ := hl
      have a1 : (-1 : ℝ) < i := by linarith
      have a2 : (i : ℝ) < 0 := by linarith
      norm_cast at a1 a2
      omega
    · have hρ : turned e = 0 := turned_of_le (by linarith [le_abs_self e])
      have hwin : (τ, e) ∈ window := ⟨q, show turned e < τ by linarith,
        show τ < 1 + turned e by linarith⟩
      exact fun hl => h.notMem_raisedFinger (.inr (.inl (by linarith [(h.lt_farT q.le).2])))
        ((h.mem_lowerCurves_window hwin).1 hl)
  · intro e τ _ _ h2 _
    exact SameSign.mem_exitSet_zero (by simp; linarith) (by simpa using SameSign.refl e)
  · intro e τ _ _ h2 _
    exact SameSign.mem_exitSet_two (by simp; linarith) (by simpa using SameSign.refl e)

/-- The copy below its last crossing, from the extra point. -/
theorem hasArc_copy {k : ℕ} (hk : k < n) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (kept R (s.copy k), s.fwd k)
        (kept R (s.copy (k + 1)), s.dir (k + 1) + 2) ∧
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (kept R (s.copy (k + 1)), s.dir (k + 1) + 2)
        (kept R (s.copy k), s.fwd k) := by
  have h := hS.knots
  obtain ⟨hw, m1, m2, -, -, -, m6, -⟩ := h.margins
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hT0 := h.apply_one_pos
  have hT1 : θ 1 ≤ θ (k + 1) := h.apply_le hk1 (Nat.succ_le_succ hk.le)
  have hkk := h.apply_lt (Nat.lt_succ_self k) (Nat.succ_le_succ hk.le)
  have hlt1 : θ (k + 1) < 1 := (h.apply_le hk (Nat.le_succ n)).trans_lt h.apply_last_lt_one
  have hk0 := (h.mem_Icc (hk.le.trans (Nat.le_succ n))).1
  set lo : ℝ := if k = 0 then 0 else copyH (θ k) with hlo
  set hi : ℝ := copyH (θ (k + 1)) with hhi
  have hlo0 : 0 ≤ lo ∧ lo < hi := by
    rw [hlo, hhi]
    split_ifs
    · exact ⟨le_rfl, copyH_pos (by linarith)⟩
    · unfold copyH
      constructor <;> linarith
  have hhi4 : 1 / 4 + θ 1 / 4 ≤ hi ∧ hi < 1 / 2 := by
    rw [hhi, copyH]
    constructor <;> linarith
  set δ := min (width n R θ / 4) (θ 1 / 16)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδw : δ ≤ width n R θ / 4 := min_le_left _ _
  have hδT : δ ≤ θ 1 / 16 := min_le_right _ _
  have hstart : 1 ≤ k → ∀ τ, lo ≤ τ → τ ≤ hi → turned τ = 4 * τ - 1 := fun hk1 τ p q => by
    rw [hlo, if_neg (by omega), copyH] at p
    exact turned_of_mem ⟨by linarith, by linarith⟩
  -- the shear on the interval
  have hρ : ∀ e τ, |e| ≤ δ → lo + 3 * |e| ≤ τ → lo < τ → τ + 3 * |e| ≤ hi → τ < hi →
      turned τ - e < θ (k + 1) ∧ (1 ≤ k → θ k < turned τ - e) := by
    intro e τ he u1 u2 u3 u4
    have := le_abs_self e
    have := neg_abs_le e
    have := abs_nonneg e
    constructor
    · rcases le_or_gt τ (1 / 4) with q | q
      · rw [turned_of_le q]
        linarith
      · rw [turned_of_mem ⟨q.le, by linarith⟩]
        rw [hhi, copyH] at u3 u4
        rcases eq_or_ne e 0 with rfl | hne
        · linarith
        · linarith [abs_pos.2 hne]
    · intro hk1
      rw [hstart hk1 τ u2.le u4.le]
      rw [hlo, if_neg (by omega), copyH] at u1 u2
      rcases eq_or_ne e 0 with rfl | hne
      · linarith
      · linarith [abs_pos.2 hne]
  have hfib : ∀ e τ, |e| ≤ δ → lo + 3 * |e| ≤ τ → lo < τ → τ + 3 * |e| ≤ hi → τ < hi →
      (turned τ - e, τ) ∉ fibres n θ := by
    intro e τ he u1 u2 u3 u4
    obtain ⟨p1, p2⟩ := hρ e τ he u1 u2 u3 u4
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [zero_add] at p1
      refine h.notMem_fibres 1 (.inr ⟨?_, ?_⟩) <;> simp only [Int.cast_one]
      · linarith [turned_nonneg τ, le_abs_self e]
      · linarith
    · exact h.notMem_fibres 0 (.inl ⟨k, hk.le, by simpa using p2 hk1, by simpa using p1⟩)
  have hsame : ∀ e τ, |e| ≤ δ → τ ∈ Icc (1 / 4 : ℝ) (1 / 2) →
      SameSign e (τ - copyH (turned τ - e)) := fun e τ _ hτ => by
    rw [show τ - copyH (turned τ - e) = e / 4 by rw [turned_of_mem hτ, copyH]; ring]
    exact ⟨fun q => by linarith, fun q => by linarith, fun q => by simp [q]⟩
  have key := fun (q : Fin (m + n + (R + R))) (k₁ : ℕ) (f : ℝ → ℝ) (j : ZMod 4)
      (hq : IsHeight n s R θ k₁ f q) (hx : ((turned lo, lo) : ℝ × ℝ) = (θ k₁ + (0 : ℤ), f (θ k₁)))
      (hexit : ∀ e τ, |e| ≤ δ → lo + 3 * |e| ≤ τ → lo < τ → τ ≤ lo + δ →
        toLocal (θ k₁) 0 f (turned τ - e, τ) ∈ exitSet j e) =>
    hS.hasArc_pair hC (F := fun e τ => ((turned τ - e, τ) : ℝ × ℝ)) (by fun_prop) hlo0.2 hδ
      (q' := kept R (s.copy (k + 1))) (k' := k + 1) (f' := copyH) (j' := 2) (i' := 0) hq
      ⟨hk, .inr (.inl ⟨hk1, rfl, rfl⟩)⟩ (by simpa using hx)
      (by
        simp only [sub_zero, Int.cast_zero, add_zero]
        rw [hhi, turned_of_mem ⟨by rw [copyH]; linarith, by rw [copyH]; linarith⟩, copyH]
        exact Prod.ext (by simp; ring) rfl)
      (fun e τ _ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      (fun τ hτ => ⟨.inl ⟨0, .inr (.inl (by simp))⟩,
        .inr (hfib 0 τ (by rw [abs_zero]; exact hδ.le) (by simpa using hτ.1.le) hτ.1
          (by simpa using hτ.2.le) hτ.2),
        fun e0 i hi' => absurd e0 (hlo0.1.trans_lt hτ.1).ne'⟩)
      (fun e τ hne he u1 u2 => by
        have hp := abs_pos.2 hne
        have hfibre := hfib e τ he u1 (by linarith) u2 (by linarith)
        refine ⟨fun hl => ?_, hfibre⟩
        have hτ0 : 0 < τ := by linarith
        have hlean := mul_nonneg h.lean_pos.le hτ0.le
        rcases lt_or_gt_of_ne hne with q | q
        · have hwin : (turned τ - e, τ) ∈ window := ⟨hτ0, show turned τ < turned τ - e by linarith,
            show turned τ - e < 1 + turned τ by linarith [neg_abs_le e]⟩
          refine h.notMem_raisedFinger (.inr (.inl ?_)) ((h.mem_lowerCurves_window hwin).1 hl)
          unfold farT
          linarith [neg_abs_le e]
        · have hwin : (turned τ - e + 1, τ) ∈ window := ⟨hτ0,
            show turned τ < turned τ - e + 1 by linarith [le_abs_self e],
            show turned τ - e + 1 < 1 + turned τ by linarith⟩
          have hl' := IsKnots.add_int_mem_lowerCurves 1 hl
          rw [Int.cast_one] at hl'
          refine h.notMem_raisedFinger (.inr (.inr ?_)) ((h.mem_lowerCurves_window hwin).1 hl')
          unfold nearT
          linarith [le_abs_self e])
      hexit
      (fun e τ he u1 u2 u3 => by
        have hτ4 : 1 / 4 ≤ τ := by linarith
        have p1 : turned τ - e < θ (k + 1) := by
          rw [turned_of_mem ⟨hτ4, by linarith⟩]
          rw [hhi, copyH] at u1 u2
          rcases eq_or_ne e 0 with rfl | hne
          · linarith
          · linarith [abs_pos.2 hne, neg_abs_le e]
        refine SameSign.mem_exitSet_two (by simp; linarith) ?_
        simpa using hsame e τ he ⟨hτ4, by linarith⟩)
  rcases Nat.eq_zero_or_pos k with rfl | hk1'
  · rw [s.copy_zero, s.fwd_zero, show (3 : ZMod 4) = s.dir 0 + 1 by rw [s.dir_zero]; rfl]
    refine key _ 0 (fun _ => 0) 1 ⟨Nat.zero_le n, .inl ⟨by rw [s.pt_zero], rfl⟩⟩ ?_ ?_
    · rw [hlo, if_pos rfl, turned_of_le (by norm_num), h.zero]
      simp
    · intro e τ he _ u2 u3
      rw [hlo, if_pos rfl] at u2 u3
      have hρ0 : turned τ = 0 := turned_of_le (by linarith)
      refine SameSign.mem_exitSet_one (by simpa using u2) ?_
      simpa [h.zero, hρ0] using SameSign.refl (-e)
  · rw [s.fwd_of_pos hk1', show s.dir k = s.dir k + 0 from (add_zero _).symm]
    refine key _ k copyH 0 ⟨hk.le, .inr (.inl ⟨hk1', rfl, rfl⟩)⟩ ?_ ?_
    · rw [hlo, if_neg (by omega), turned_of_mem ⟨by rw [copyH]; linarith,
        by rw [copyH]; linarith⟩, copyH]
      exact Prod.ext (by simp; ring) rfl
    · intro e τ he u1 u2 u3
      have hτI : τ ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
        rw [hlo, if_neg (by omega), copyH] at u2 u3
        constructor <;> linarith [h.apply_le hk.le (Nat.le_succ n)]
      refine SameSign.mem_exitSet_zero ?_ (by simpa using hsame e τ he hτI)
      rw [hlo, if_neg (by omega), copyH] at u1 u2
      simp only [Int.cast_zero, sub_zero]
      rw [turned_of_mem hτI]
      rcases eq_or_ne e 0 with rfl | hne
      · linarith
      · linarith [abs_pos.2 hne, le_abs_self e]

/-- Arcs along a fibre. -/
theorem hasArc_fibre {k : ℕ} (hk : 1 ≤ k) {f f' : ℝ → ℝ} {q q' : Fin (m + n + (R + R))}
    (hq : IsHeight n s R θ k f q) (hq' : IsHeight n s R θ k f' q')
    (hbetween : ∀ t ∈ Ioo (θ k - η) (θ k + η), 0 ≤ f t ∧ f t < f' t ∧ f' t ≤ 1 ∧
      ∀ v ∈ Ioo (f t) (f' t), (t, v) ∉ lowerCurves n R θ) :
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (q, s.dir k + 1) (q', s.dir k + 3) ∧
    HasArc (C ∩ U)
      (((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j)) ∪ ⋃ j, range (b j))
      (newPoint (n := n) W pt R θ) c' (q', s.dir k + 3) (q, s.dir k + 1) := by
  have h := hS.knots
  have hη := hC.gap
  set δ := min (η / 2) (1 / 12)
  have hδ : 0 < δ := lt_min (by linarith [hη.pos]) (by norm_num)
  have hmem : ∀ e, |e| ≤ δ → θ k - e ∈ Ioo (θ k - η) (θ k + η) := fun e he => by
    obtain ⟨a1, a2⟩ := abs_le.1 (he.trans (min_le_left _ _))
    constructor <;> linarith [hη.pos]
  have hval : ∀ e τ, |e| ≤ δ → 0 < τ → τ < 1 →
      (1 - τ) * f (θ k - e) + τ * f' (θ k - e) ∈ Ioo (f (θ k - e)) (f' (θ k - e)) := by
    intro e τ he h0 h1
    obtain ⟨-, hlt, -⟩ := hbetween _ (hmem e he)
    have := mul_pos h0 (sub_pos.2 hlt)
    have := mul_lt_mul_of_pos_right h1 (sub_pos.2 hlt)
    constructor <;> linarith
  refine hS.hasArc_pair hC (x := 0) (y := 1) (δ := δ) (i := 0) (i' := 0) (j := 1) (j' := 3)
    (F := fun e τ => ((θ k - e, (1 - τ) * f (θ k - e) + τ * f' (θ k - e)) : ℝ × ℝ))
    (by have := hq.continuous; have := hq'.continuous; fun_prop) one_pos hδ hq hq' (by simp)
    (by simp) (fun e τ he hτ => ?_) (fun τ hτ => ?_) (fun e τ hne he u1 u2 => ?_)
    (fun e τ he _ u2 u3 => ?_) fun e τ he _ u2 u3 => ?_
  · obtain ⟨p0, p1, p2, -⟩ := hbetween _ (hmem e he)
    have := mul_nonneg hτ.1 (sub_pos.2 p1).le
    have := mul_le_mul_of_nonneg_right hτ.2 (sub_pos.2 p1).le
    constructor <;> linarith
  · have h0 : |(0 : ℝ)| ≤ δ := by rw [abs_zero]; exact hδ.le
    obtain ⟨p0, -, -, p3⟩ := hbetween _ (hmem 0 h0)
    have hv := hval 0 τ h0 hτ.1 hτ.2
    refine ⟨.inr ⟨0, k, hk, hq.1, by simp⟩, .inl (p3 _ hv), fun e0 => ?_⟩
    exact absurd e0 (p0.trans_lt hv.1).ne'
  · obtain ⟨-, -, -, p3⟩ := hbetween _ (hmem e he)
    have hp := abs_pos.2 hne
    refine ⟨p3 _ (hval e τ he (by linarith) (by linarith)), fun hf => ?_⟩
    rw [h.mem_fibres_iff_of_mem hη hq.1 (hmem e he)] at hf
    exact hne (by linarith [hf.2])
  · have hd : δ ≤ 1 / 12 := min_le_right _ _
    obtain ⟨-, p1, -, -⟩ := hbetween _ (hmem e he)
    refine SameSign.mem_exitSet_one ?_ (by simpa using SameSign.refl (-e))
    simp only [Int.cast_zero, sub_zero]
    linarith [mul_pos u2 (sub_pos.2 p1)]
  · obtain ⟨-, p1, -, -⟩ := hbetween _ (hmem e he)
    refine SameSign.mem_exitSet_three ?_ (by simpa using SameSign.refl (-e))
    simp only [Int.cast_zero, sub_zero]
    linarith [mul_pos (sub_pos.2 u2) (sub_pos.2 p1)]

end IsSetting

end FloerTheory.BorderedUniqueness.FingerDrawing

end
