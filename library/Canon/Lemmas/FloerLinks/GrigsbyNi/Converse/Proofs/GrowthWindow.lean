/-
Lemmas only: where the lines of thin tubes of strands meet one slice.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthThin
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Lines

/-!
# The crossing of a slice by thin tubes

In a thin tube about a strand every mean of the height and the parameter takes a whole value on a
period of a line only once, in the window, and the value is then zero; the time of this crossing is
continuous in the weight and the line.

## Main definitions

* `FloerLinks.GrigsbyNi.lineSlide`

## Main results

* `FloerLinks.GrigsbyNi.IsThinTube.eq_zero_of_slide_eq_int`
* `FloerLinks.GrigsbyNi.IsThinTube.exists_crossing`
-/

noncomputable section

open Set Metric Function Filter Topology Knot Braid.ClosedBraid
open scoped ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} {E : StrandFamily n} {ρ η : ℝ}
  {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ} {tube : Fin n → ℝ × ℂ → ℂ × ℝ}

/-- The mean, of weight `l`, of the height along a line of a tube and its parameter. -/
def lineSlide (tube : Fin n → ℝ × ℂ → ℂ × ℝ) (i : Fin n) (l : ℝ) (w : ℂ) (s : ℝ) : ℝ :=
  (1 - l) * (tube i (s, w)).2 + l * s

/-- A tube of a strand, moved by whole steps, is the raised tube of another strand. -/
theorem IsStrandTube.exists_add_int {c : Fin (numCycles E.next) → ℤ}
    (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (i : Fin n) (s : ℝ) (w : ℂ) (l : ℤ) :
    ∃ i', tube i' (s + l, w) = ((tube i (s, w)).1, (tube i (s, w)).2 + l) := by
  induction l using Int.induction_on generalizing i with
  | zero => exact ⟨i, by simp⟩
  | succ k ih =>
    obtain ⟨i', hi⟩ := ih i
    refine ⟨E.next.symm i', ?_⟩
    rw [show s + ((k + 1 : ℤ) : ℝ) = s + ((k : ℤ) : ℝ) + 1 by push_cast; ring, h.add_one hτ,
      Equiv.apply_symm_apply, hi]
    push_cast
    simp [add_assoc]
  | pred k ih =>
    obtain ⟨i', hi⟩ := ih i
    refine ⟨E.next i', ?_⟩
    have h1 := h.add_one hτ i' (s + ((-(k : ℤ) - 1 : ℤ) : ℝ)) w
    rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
      hi] at h1
    refine Prod.ext (congrArg Prod.fst h1).symm ?_
    have h2 := congrArg Prod.snd h1
    simp only at h2 ⊢
    push_cast at h2 ⊢
    linarith

/-- Points of the tubes over one point, less than a period apart, are one point of one tube. -/
theorem IsStrandTube.eq_of_torusProj_eq {c : Fin (numCycles E.next) → ℤ}
    (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) {i i' : Fin n} {s s' : ℝ} {w w' : ℂ}
    (he : torusProj 0 (tube i (s, w)) = torusProj 0 (tube i' (s', w'))) (hs : |s - s'| < 1) :
    i = i' ∧ s = s' ∧ w = w' := by
  obtain ⟨l, hl⟩ := (torusProj_eq_iff 0).1 he
  obtain ⟨i'', hi⟩ := h.exists_add_int hτ i s w l
  obtain ⟨-, hp⟩ := h.injective hτ _ _ _ _ (hi.trans hl.symm)
  obtain ⟨hs', rfl⟩ := Prod.mk.injEq .. ▸ hp
  have hl0 : l = 0 := by
    have h1 : |(l : ℝ)| < 1 := by
      rw [show s - s' = -(l : ℝ) by linarith, abs_neg] at hs
      exact hs
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h1
    exact Int.abs_lt_one_iff.1 h1
  subst hl0
  simp only [Int.cast_zero, add_zero] at hl hs'
  exact ⟨(h.injective hτ _ _ _ _ (hl.trans (by rw [hs']))).1.symm, hs', rfl⟩

/-- An unturned tube of a strand is its cycle's tube, a number of steps further and lower. -/
theorem IsStrandTube.exists_eq_zero (h : IsStrandTube E τ 0 tube) (i : Fin n) :
    ∃ (j : Fin (numCycles E.next)) (e : ℤ), ∀ (s : ℝ) (w : ℂ), tube i (s, w) =
      ((τ j (2 * π / Function.minimalPeriod E.next (cycleMin E.next j) * (s + e), w)).1,
        (τ j (2 * π / Function.minimalPeriod E.next (cycleMin E.next j) * (s + e), w)).2 - e) := by
  obtain ⟨j, e, -, ht⟩ := h.exists_eq i
  exact ⟨j, e, fun s w => by simpa using ht s w⟩

/-- Every point over a lifted tube is over a period of a tube of a strand that starts at any given
parameter. -/
theorem IsStrandTube.exists_mem_Ico {c : Fin (numCycles E.next) → ℤ}
    (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (b : ℝ) (j : Fin (numCycles E.next))
    (θ : ℝ) (w : ℂ) : ∃ (i : Fin n) (s : ℝ) (v : ℂ),
      s ∈ Ico b (b + 1) ∧ ‖v‖ = ‖w‖ ∧ torusProj 0 (τ j (θ, w)) = torusProj 0 (tube i (s, v)) := by
  obtain ⟨i, s, v, hv, he⟩ := h.exists_strand j θ w
  obtain ⟨i', hi⟩ := h.exists_add_int hτ i s v (-⌊s - b⌋)
  refine ⟨i', _, v, ⟨?_, ?_⟩, hv, by rw [he, hi, torusProj_add_int]⟩
  · push_cast
    linarith [Int.floor_le (s - b)]
  · push_cast
    linarith [Int.lt_floor_add_one (s - b)]

/-- The speed of a mean. -/
theorem IsStrandTube.hasDerivAt_slide {c : Fin (numCycles E.next) → ℤ}
    (h : IsStrandTube E τ c tube) (hτ : IsLiftedTube E ρ τ) (i : Fin n) (l : ℝ) (w : ℂ) (s : ℝ) :
    HasDerivAt (lineSlide tube i l w)
      ((1 - l) * deriv (fun x => (tube i (x, w)).2) s + l) s := by
  have hd : DifferentiableAt ℝ (fun x => (tube i (x, w)).2) s :=
    ((h.contDiff hτ i).snd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s
  exact (hd.hasDerivAt.const_mul (1 - l)).add (by simpa using (hasDerivAt_id s).const_mul l)

namespace IsThinTube

variable (ht : IsThinTube E η tube) (h : IsStrandTube E τ 0 tube) (hτ : IsLiftedTube E ρ τ)
include ht h hτ

/-- The height is below zero and above minus one at the start of a window. -/
theorem height_neg (i : Fin n) {w : ℂ} (hw : ‖w‖ ≤ 3) : (tube i (-η, w)).2 ∈ Ioo (-1 : ℝ) 0 := by
  have h1 := congrArg Prod.snd (h.add_one hτ (E.next.symm i) (-η) w)
  rw [Equiv.apply_symm_apply] at h1
  have h2 := ht.mapsTo (E.next.symm i) w hw
    (x := -η + 1) ⟨by linarith [ht.lt_half], by linarith⟩
  simp only at h1 h2
  rw [h1] at h2
  constructor <;> linarith [h2.1, h2.2]

omit h hτ in
/-- In a window a mean rises. -/
theorem slide_speed_pos (i : Fin n) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 3)
    {s : ℝ} (hs : s ∈ Icc (-η) η) : 0 < (1 - l) * deriv (fun x => (tube i (x, w)).2) s + l := by
  rcases hl.1.lt_or_eq with h0 | h0
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hl.2) (ht.deriv_pos i w hw s hs).le) h0
  · simpa [← h0] using ht.deriv_pos i w hw s hs

/-- In a window a mean is strictly increasing. -/
theorem strictMonoOn_slide (i : Fin n) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    StrictMonoOn (lineSlide tube i l w) (Icc (-η) η) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun s _ => (h.hasDerivAt_slide hτ i l w s).continuousAt.continuousWithinAt)
    (fun s _ => (h.hasDerivAt_slide hτ i l w s).hasDerivWithinAt)
    fun _ hs => ht.slide_speed_pos i hl hw (interior_subset hs)

/-- At the ends of a window a mean lies strictly between zero and the whole numbers next to it. -/
theorem slide_ends (i : Fin n) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    lineSlide tube i l w (-η) ∈ Ioo (-1 : ℝ) 0 ∧ lineSlide tube i l w η ∈ Ioo (0 : ℝ) 1 := by
  have h1 := ht.height_neg h hτ i hw
  have h2 : (tube i (η, w)).2 ∈ Ioo (0 : ℝ) 1 :=
    ht.mapsTo i w hw ⟨le_rfl, by linarith [ht.lt_half]⟩
  have hη := ht.pos
  have hη1 := ht.lt_half
  unfold lineSlide
  rcases hl.1.lt_or_eq with h0 | h0
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [h1.1, h1.2, h2.1, h2.2, hl.2, mul_pos h0 hη]
  · subst h0
    simpa using And.intro h1 h2

/-- **A whole value of a mean on a period is a zero in the window.** -/
theorem eq_zero_of_slide_eq_int (i : Fin n) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : ‖w‖ ≤ 3) {s : ℝ} (hs : s ∈ Ico (-η) (1 - η)) {k : ℤ} (hk : lineSlide tube i l w s = k) :
    s ∈ Icc (-η) η ∧ lineSlide tube i l w s = 0 := by
  rcases le_or_gt s η with hsη | hsη
  · have hm := ht.strictMonoOn_slide h hτ i hl hw
    obtain ⟨e1, e2⟩ := ht.slide_ends h hτ i hl hw
    have hη := ht.pos
    have g1 := hm.monotoneOn (left_mem_Icc.2 (by linarith)) ⟨hs.1, hsη⟩ hs.1
    have g2 := hm.monotoneOn ⟨hs.1, hsη⟩ (right_mem_Icc.2 (by linarith)) hsη
    have k1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [e1.1]
    have k2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [e2.2]
    rw [Int.cast_lt] at k1 k2
    exact ⟨⟨hs.1, hsη⟩, by rw [hk, show k = 0 by omega, Int.cast_zero]⟩
  · exfalso
    have hh : (tube i (s, w)).2 ∈ Ioo (0 : ℝ) 1 := ht.mapsTo i w hw ⟨hsη.le, hs.2.le⟩
    have hs0 : 0 < s := ht.pos.trans hsη
    have hs1 : s < 1 := by linarith [hs.2, ht.pos]
    have k1 : ((0 : ℤ) : ℝ) < k := by
      rw [← hk, lineSlide]
      push_cast
      rcases hl.1.lt_or_eq with h0 | h0
      · nlinarith [hh.1, hl.2]
      · subst h0; simpa using hh.1
    have k2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [← hk, lineSlide]
      push_cast
      rcases hl.1.lt_or_eq with h0 | h0
      · nlinarith [hh.2, hl.2]
      · subst h0; simpa using hh.2
    rw [Int.cast_lt] at k1 k2
    omega

/-- **The crossing of the slice is continuous in the weight and the line.** -/
theorem exists_crossing : ∃ γ : Fin n → ℝ × ℂ → ℝ,
    (∀ i, ContinuousOn (γ i) (Icc 0 1 ×ˢ closedBall 0 3)) ∧
      ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ 3 →
        γ i (l, w) ∈ Icc (-η) η ∧ lineSlide tube i l w (γ i (l, w)) = 0 ∧
          ∀ s ∈ Icc (-η) η, lineSlide tube i l w s = 0 → s = γ i (l, w) := by
  have hc : ∀ i (q : ℝ × ℂ), q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 3 →
      ∃ x, x ∈ Ioo (-η) η ∧ lineSlide tube i q.1 q.2 x = 0 := fun i q ⟨hl, hw⟩ => by
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨e1, e2⟩ := ht.slide_ends h hτ i hl hw
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (show -η ≤ η by linarith [ht.pos])
      (fun s _ => (h.hasDerivAt_slide hτ i q.1 q.2 s).continuousAt.continuousWithinAt)
      ⟨e1.2, e2.1⟩
    exact ⟨x, hx, hx0⟩
  choose! γ hγ hγ0 using hc
  refine ⟨γ, fun i => ?_, fun i l hl w hw => ?_⟩
  · set clamp : ℝ → ℝ := fun x => max (-η) (min x η)
    refine continuousOn_crossing (m := 0) (f := fun q x => lineSlide tube i q.1 q.2 (clamp x))
      (fun x => ?_) fun q hq => ?_
    · have hcd := (h.contDiff hτ i).continuous
      exact (by unfold lineSlide; fun_prop : Continuous fun q : ℝ × ℂ =>
        lineSlide tube i q.1 q.2 (clamp x)).continuousOn
    have hmem : ∀ x, clamp x ∈ Icc (-η) η := fun x =>
      ⟨le_max_left _ _, max_le (by linarith [ht.pos]) (min_le_right _ _)⟩
    have hm := ht.strictMonoOn_slide h hτ i hq.1 (mem_closedBall_zero_iff.1 hq.2)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> rw [← hγ0 i q hq]
    · exact hm (hmem x) (Ioo_subset_Icc_self (hγ i q hq))
        (max_lt (hγ i q hq).1 (min_lt_of_left_lt hx))
    · exact hm (Ioo_subset_Icc_self (hγ i q hq)) (hmem x)
        (lt_max_of_lt_right (lt_min hx (hγ i q hq).2))
  · have hq : (l, w) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 3 :=
      ⟨hl, mem_closedBall_zero_iff.2 hw⟩
    exact ⟨Ioo_subset_Icc_self (hγ i _ hq), hγ0 i _ hq, fun s hs h0 =>
      (ht.strictMonoOn_slide h hτ i hl hw).injOn hs (Ioo_subset_Icc_self (hγ i _ hq))
        (h0.trans (hγ0 i _ hq).symm)⟩

end IsThinTube

end FloerLinks.GrigsbyNi

end
