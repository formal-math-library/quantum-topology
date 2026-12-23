/-
Slices are barriers for discs over a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Barrier
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutLine
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TurnLift

/-!
# Slices are barriers

Along the boundary of a disc of the quadric over a thin knot, the turn round the axis is a multiple
of `π` in all, and on its way it never goes back, or beyond the end, by more than one slice.

## Main results

* `KnotContact.IsTurnLift.exists_turn`: the turn along the boundary if `v` has no zero.
* `KnotContact.IsTurnLift.neg_le_sum_Icc`: no part of the boundary goes back by more than a slice.
* `KnotContact.IsTurnLift.exists_room`: the boundary stays in one room if `u` and `v` have no zero.
* `KnotContact.IsTurnLift.exists_sum_eq`, `KnotContact.IsTurnLift.exists_sum_eq_neg`: the turns of
  the arcs if `v` or `u` has no zero.
-/

open Set Filter Topology Real

namespace KnotContact

namespace IsTurnLift

variable {u v : ℂ → ℂ} {m k : ℕ} {t : Fin k → ℝ} {Ψ : ℝ → ℝ} {a b : Fin (k + 1) → ℝ}

theorem tendsto_arcStart (h : IsTurnLift u v m t Ψ a b) (i : Fin (k + 1)) :
    Tendsto Ψ (arcStart t i) (𝓝 (a i)) :=
  Fin.cases h.tendsto_atBot h.tendsto_right i

theorem tendsto_arcEnd (h : IsTurnLift u v m t Ψ a b) (i : Fin (k + 1)) :
    Tendsto Ψ (arcEnd t i) (𝓝 (b i)) := by
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simpa [arcEnd] using h.tendsto_atTop
  · simpa [arcEnd] using h.tendsto_left l

/-- The slices next to one. -/
private theorem exists_int_slice (hm : 0 < m) (e σ : ℤ) {x : ℝ} (hx : sin (2 * m * x) = 0) :
    ∃ l : ℤ, m * (2 * x + 2 * π * e + σ * (π / m)) = π * l := by
  obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.1 hx
  have h1 : m * (π / m) = π := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')
  refine ⟨l + 2 * m * e + σ, ?_⟩
  push_cast
  linear_combination -hl + σ * h1

/-- The end of an arc is to the right of the earlier arcs. -/
private theorem eventually_le_arcEnd {i j : Fin (k + 1)} (hij : i ≤ j) {s : ℝ}
    (hs : s ∈ cutArc t i) : ∀ᶠ r in arcEnd t j, s ≤ r := by
  revert hij
  refine Fin.lastCases (fun _ => ?_) (fun l hl => ?_) j
  · simpa [arcEnd] using eventually_ge_atTop s
  · have h1 := hs l
    rw [if_neg hl.not_gt] at h1
    rw [arcEnd, Fin.snoc_castSucc]
    filter_upwards [Ioo_mem_nhdsLT h1] with r hr using hr.1.le

/-- **Slices are barriers.**  If `v` has no zero, the argument of `u / v` passes those of the slices
only upwards. -/
private theorem exists_barrier (h : IsTurnLift u v m t Ψ a b)
    (hv : ∀ z ∈ upperHalf, v z ≠ 0) : ∃ (ψ : ℝ → ℝ) (n : Fin (k + 1) → ℤ),
      (∀ i, ∀ s ∈ cutArc t i, ψ s = 2 * Ψ s + 2 * π * n i) ∧
      (∀ i, Tendsto ψ (arcStart t i) (𝓝 (2 * a i + 2 * π * n i))) ∧
      (∀ i, Tendsto ψ (arcEnd t i) (𝓝 (2 * b i + 2 * π * n i))) ∧
      (∀ i, 2 * ∑ j ∈ Finset.Iic i, (b j - a j) =
        2 * b i + 2 * π * n i - (2 * a 0 + 2 * π * n 0)) ∧
      (∀ (c : ℝ) (l : ℤ), m * c = π * l → ∀ s r : ℝ, s ≤ r → c < ψ s → c ≤ ψ r) ∧
      ∃ N : ℕ, 2 * ∑ i, (b i - a i) = 2 * π * N ∧ (N = 0 → ∀ z ∈ upperHalf, u z ≠ 0) := by
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ upperHalf := fun s => by simp [upperHalf]
  obtain ⟨p, q, hp, hpq, hup, hvq⟩ := h.exists_tendsto
  have hq : q ≠ 0 := norm_ne_zero_iff.1 (hpq ▸ norm_ne_zero_iff.2 hp)
  have hg : ContinuousOn (fun z => u z / v z) upperHalf := h.continuousOn.1.div h.continuousOn.2 hv
  have hd : DifferentiableOn ℂ (fun z => u z / v z) {z | 0 < z.im} :=
    h.differentiableOn.1.div h.differentiableOn.2 fun z hz =>
      hv z (show 0 ≤ z.im from le_of_lt hz)
  have hl := hup.div hvq hq
  have h0 : ∀ s : ℝ, u s / v s ≠ 0 := fun s => div_ne_zero (h.ne_zero s).1 (h.ne_zero s).2
  obtain ⟨ψ, hψ, hψg⟩ := exists_hasArg (f := fun s : ℝ => u s / v s)
    (hg.comp_continuous Complex.continuous_ofReal hreal) h0
  -- the argument is twice the turn
  obtain ⟨n, hn, hx, hy, hsum⟩ := exists_argument_arcs h.strictMono hψ hψg
    (G := fun _ s => 2 * Ψ s) (fun i s hs => ((h.continuousAt s
      (ne_of_mem_cutArc hs)).const_mul 2).continuousWithinAt)
    (fun i s hs => by
      refine ⟨‖u s‖ / ‖v s‖, div_pos (norm_pos_iff.2 (h.ne_zero s).1)
        (norm_pos_iff.2 (h.ne_zero s).2), ?_⟩
      rw [div_eq_iff (h.ne_zero s).2, Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact (h.eq s (ne_of_mem_cutArc hs)).trans (mul_right_comm _ _ _))
    (fun i => (h.tendsto_arcStart i).const_mul 2) fun i => (h.tendsto_arcEnd i).const_mul 2
  have hP (i : Fin (k + 1)) : 2 * ∑ j ∈ Finset.Iic i, (b j - a j) =
      2 * b i + 2 * π * n i - (2 * a 0 + 2 * π * n 0) := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
  obtain ⟨N, hN, hN0⟩ := exists_nat_argument_change hg hd hl (div_ne_zero hp hq) h0 hψ
    (fun s => (hψg s).norm_eq) (hx 0) (by simpa [arcEnd] using hy (Fin.last k))
  have hbar : ∀ (c : ℝ) (l : ℤ), m * c = π * l → ∀ s r : ℝ, s ≤ r → ψ s ∈ Ioo c (c + 2 * π) →
      ψ r ∉ Ioo (c - 2 * π) c := by
    intro c l hc s r hsr hs hr
    have h1 : HasArg (Complex.exp ((-c : ℝ) * Complex.I)) (-c) := ⟨1, one_pos, by simp⟩
    have hn1 : ‖Complex.exp ((-c : ℝ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h2 : ∀ {x : ℝ} {e : ℤ}, 2 * π * e < x → x < 2 * π * (e + 1) →
        ⌊x / (2 * π)⌋ = e ∧ ∀ d : ℤ, x ≠ 2 * π * d := fun {x e} h2 h3 => by
      refine ⟨Int.floor_eq_iff.2 ⟨?_, ?_⟩, fun d hd => ?_⟩
      · rw [le_div_iff₀ (by positivity)]
        linarith
      · rw [div_lt_iff₀ (by positivity)]
        linarith
      · rw [hd, mul_lt_mul_iff_right₀ (by positivity)] at h2 h3
        have h4 : e < d := by exact_mod_cast h2
        have h5 : d < e + 1 := by exact_mod_cast h3
        omega
    obtain ⟨h3, h3'⟩ := h2 (x := ψ s + -c) (e := 0) (by
      rw [Int.cast_zero, mul_zero]
      linarith [hs.1]) (by
      rw [Int.cast_zero, zero_add, mul_one]
      linarith [hs.2])
    obtain ⟨h4, h4'⟩ := h2 (x := ψ r + -c) (e := -1) (by
      push_cast
      linarith [hr.1]) (by
      push_cast
      linarith [hr.2])
    have h5 := floor_le_floor_of_barrier
      (g := fun z => u z / v z * Complex.exp ((-c : ℝ) * Complex.I)) (ψ := fun s => ψ s + -c)
      (hg.mul continuousOn_const) (hd.mul_const _) (hl.mul_const _)
      (fun s => mul_ne_zero (h0 s) h1.ne_zero) (hψ.add continuous_const)
      (fun s => ((hψg s).mul h1).norm_eq) (fun s d hs => by
        rw [norm_mul, hn1, mul_one, norm_div,
          div_eq_one_iff_eq (norm_ne_zero_iff.2 (h.ne_zero s).2)]
        by_cases h6 : ∀ j, s ≠ t j
        · obtain ⟨i, hi⟩ := exists_mem_cutArc h.strictMono h6
          refine h.norm_eq s h6 (Real.sin_eq_zero_iff.2 ⟨l + 2 * m * (d - n i), ?_⟩)
          have h7 := hn i s hi
          push_cast
          linear_combination m * (h7 - hs) - hc
        · push Not at h6
          obtain ⟨j, rfl⟩ := h6
          exact h.norm_eq_cut j)
      (fun _ => by rw [norm_mul, hn1, mul_one, norm_div, hpq, div_self (norm_ne_zero_iff.2 hq)])
      hsr h3' h4'
    rw [h3, h4] at h5
    omega
  refine ⟨ψ, n, hn, hx, hy, hP, fun c l hc s r hsr hs => ?_, N, ?_, fun h1 z hz => ?_⟩
  · -- the last point before `r` that is not below the slice
    by_contra! hr
    obtain ⟨s', hs', h1⟩ := intermediate_value_Icc' hsr hψ.continuousOn
      (show max (ψ r) (min (ψ s) (c + π)) ∈ Icc (ψ r) (ψ s) from
        ⟨le_max_left _ _, max_le (hr.trans hs).le (min_le_left _ _)⟩)
    have h2 : c < min (ψ s) (c + π) := lt_min hs (by linarith [pi_pos])
    rw [max_eq_right (hr.trans h2).le] at h1
    obtain ⟨r', hr', h3⟩ := intermediate_value_Icc' hs'.2 hψ.continuousOn
      (show max (ψ r) (c - π) ∈ Icc (ψ r) (ψ s') from ⟨le_max_left _ _, by
        rw [h1]
        exact max_le (hr.trans h2).le (by linarith [pi_pos])⟩)
    refine hbar c l hc s' r' hr'.1 ⟨h1 ▸ h2, ?_⟩ ⟨?_, ?_⟩
    · rw [h1]
      exact (min_le_right _ _).trans_lt (by linarith [pi_pos])
    · rw [h3]
      exact lt_max_of_lt_right (by linarith [pi_pos])
    · rw [h3]
      exact max_lt hr (by linarith [pi_pos])
  · have h1 := hP (Fin.last k)
    rw [← Fin.top_eq_last, Finset.Iic_top, Fin.top_eq_last] at h1
    linarith
  · rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h2 | h2
    · rw [← show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simpa using h2)]
      exact (h.ne_zero z.re).1
    · exact (div_ne_zero_iff.1 (hN0 h1 z h2)).1

/-- **The turn.**  If `v` has no zero, the boundary turns round the axis by a multiple of `π`, and
on its way it never goes back, or beyond the end, by more than one slice. -/
theorem exists_turn (hm : 0 < m) (h : IsTurnLift u v m t Ψ a b) (hv : ∀ z ∈ upperHalf, v z ≠ 0) :
    ∃ N : ℕ, ∑ i, (b i - a i) = π * N ∧ (N = 0 → ∀ z ∈ upperHalf, u z ≠ 0) ∧
      ∀ i, ∀ s ∈ cutArc t i, ∑ j ∈ Finset.Iio i, (b j - a j) + (Ψ s - a i) ∈
        Icc (-(π / (2 * m))) (π * N + π / (2 * m)) := by
  obtain ⟨ψ, n, hn, hx, hy, hP, hbar, N, hN, hN0⟩ := h.exists_barrier hv
  have hfirst : Tendsto ψ atBot (𝓝 (2 * a 0 + 2 * π * n 0)) := hx 0
  have hlast : Tendsto ψ atTop (𝓝 (2 * b (Fin.last k) + 2 * π * n (Fin.last k))) := by
    simpa [arcEnd] using hy (Fin.last k)
  have h1 : 0 < π / m := div_pos pi_pos (Nat.cast_pos.2 hm)
  refine ⟨N, by linarith, hN0, fun i s hs => ?_⟩
  obtain ⟨l, hl⟩ := exists_int_slice hm (n 0) (-1) (h.sin_eq_zero 0).1
  obtain ⟨l', hl'⟩ := exists_int_slice hm (n (Fin.last k)) 1 (h.sin_eq_zero (Fin.last k)).2
  obtain ⟨s', hs', h2⟩ := ((hfirst.eventually_const_lt (show _ - _ < _ from sub_lt_self _ h1)).and
    (eventually_le_atBot s)).exists
  have h3 := hbar _ l (by linear_combination hl) s' s h2 hs'
  have h4 : ψ s ≤ 2 * b (Fin.last k) + 2 * π * n (Fin.last k) + π / m := by
    by_contra! h4
    exact (lt_add_of_pos_right _ h1).not_ge (ge_of_tendsto hlast
      ((eventually_ge_atTop s).mono fun r hr => hbar _ l' (by linear_combination hl') s r hr h4))
  have h5 := hP i
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp)] at h5
  have h6 := hP (Fin.last k)
  rw [← Fin.top_eq_last, Finset.Iic_top, Fin.top_eq_last] at h6
  have h7 := hn i s hs
  have h8 : π / (2 * m) = π / m / 2 := by ring
  rw [h8]
  constructor <;> linarith

/-- No part of the boundary goes back by more than one slice. -/
theorem neg_le_sum_Icc (hm : 0 < m) (h : IsTurnLift u v m t Ψ a b) (hv : ∀ z ∈ upperHalf, v z ≠ 0)
    (i j : Fin (k + 1)) : -(π / (2 * m)) ≤ ∑ l ∈ Finset.Icc i j, (b l - a l) := by
  have h1 : 0 < π / m := div_pos pi_pos (Nat.cast_pos.2 hm)
  have h2 : π / (2 * m) = π / m / 2 := by ring
  rcases lt_or_ge j i with hij | hij
  · rw [Finset.Icc_eq_empty (not_le.2 hij), Finset.sum_empty, h2]
    linarith
  obtain ⟨ψ, n, -, hx, hy, hP, hbar, -⟩ := h.exists_barrier hv
  obtain ⟨l, hl⟩ := exists_int_slice hm (n i) (-1) (h.sin_eq_zero i).1
  have := arcStart_neBot (t := t) i
  have := arcEnd_neBot (t := t) j
  obtain ⟨s, hs, h3⟩ := (((hx i).eventually_const_lt (show _ - _ < _ from sub_lt_self _ h1)).and
    (cutArc_mem_arcStart h.strictMono i)).exists
  have h4 := ge_of_tendsto (hy j) ((eventually_le_arcEnd hij h3).mono fun r hr =>
    hbar _ l (by linear_combination hl) s r hr hs)
  have h5 := hP i
  have h6 := hP j
  have h7 : Finset.Iic j = Finset.Iio i ∪ Finset.Icc i j := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Iio, Finset.mem_Icc]
    grind
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp)] at h5
  rw [h7, Finset.sum_union (Finset.disjoint_left.2 fun x hx hx' =>
    (Finset.mem_Iio.1 hx).not_ge (Finset.mem_Icc.1 hx').1)] at h6
  rw [h2]
  linarith

/-- The same at the ends of the arcs. -/
theorem exists_sum_eq (hm : 0 < m) (h : IsTurnLift u v m t Ψ a b)
    (hv : ∀ z ∈ upperHalf, v z ≠ 0) :
    ∃ N : ℕ, ∑ i, (b i - a i) = π * N ∧ (N = 0 → ∀ z ∈ upperHalf, u z ≠ 0) ∧
      ∀ i, ∑ j ∈ Finset.Iic i, (b j - a j) ∈ Icc (-(π / (2 * m))) (π * N + π / (2 * m)) := by
  obtain ⟨N, h1, h2, h3⟩ := h.exists_turn hm hv
  refine ⟨N, h1, h2, fun i => ?_⟩
  have := arcEnd_neBot (t := t) i
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm (b i - a i)]
  exact isClosed_Icc.mem_of_tendsto (((h.tendsto_arcEnd i).sub_const _).const_add _)
    (mem_of_superset (cutArc_mem_arcEnd h.strictMono i) (h3 i))

/-- No point of the boundary is more than one slice beyond the end of its arc or of a later one. -/
theorem le_sum_Iic (hm : 0 < m) (h : IsTurnLift u v m t Ψ a b) (hv : ∀ z ∈ upperHalf, v z ≠ 0)
    {i j : Fin (k + 1)} (hij : i ≤ j) {s : ℝ} (hs : s ∈ cutArc t i) :
    ∑ l ∈ Finset.Iio i, (b l - a l) + (Ψ s - a i) ≤
      ∑ l ∈ Finset.Iic j, (b l - a l) + π / (2 * m) := by
  have h1 : 0 < π / m := div_pos pi_pos (Nat.cast_pos.2 hm)
  have h2 : π / (2 * m) = π / m / 2 := by ring
  obtain ⟨ψ, n, hn, -, hy, hP, hbar, -⟩ := h.exists_barrier hv
  obtain ⟨l, hl⟩ := exists_int_slice hm (n j) 1 (h.sin_eq_zero j).2
  have := arcEnd_neBot (t := t) j
  have h3 : ψ s ≤ 2 * b j + 2 * π * n j + π / m := by
    by_contra! h3
    exact (lt_add_of_pos_right _ h1).not_ge (ge_of_tendsto (hy j)
      ((eventually_le_arcEnd hij hs).mono fun r hr => hbar _ l (by linear_combination hl) s r hr h3))
  have h4 := hP i
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp)] at h4
  have h5 := hP j
  have h6 := hn i s hs
  rw [h2]
  linarith

/-- The inverse quotient turns back. -/
theorem symm (h : IsTurnLift u v m t Ψ a b) :
    IsTurnLift v u m t (fun s => -Ψ s) (fun i => -a i) fun i => -b i where
  strictMono := h.strictMono
  continuousOn := h.continuousOn.symm
  differentiableOn := h.differentiableOn.symm
  exists_tendsto := by
    obtain ⟨p, q, hp, hpq, hu, hv⟩ := h.exists_tendsto
    exact ⟨q, p, norm_ne_zero_iff.1 (hpq ▸ norm_ne_zero_iff.2 hp), hpq.symm, hv, hu⟩
  ne_zero s := (h.ne_zero s).symm
  eq s hs := by
    have h1 := h.eq s hs
    have h2 : (‖u s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne_zero s).1
    have h3 : (‖v s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.ne_zero s).2
    have h4 : Complex.exp (2 * Ψ s * Complex.I) * Complex.exp (2 * (-Ψ s : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    have h5 : (‖v s‖ / ‖u s‖ : ℂ) * (‖u s‖ / ‖v s‖) = 1 := by field_simp
    push_cast at h1 h4 ⊢
    linear_combination (-(‖v s‖ / ‖u s‖ : ℂ) * Complex.exp (2 * -Ψ s * Complex.I)) * h1 -
      v s * (‖v s‖ / ‖u s‖) * (‖u s‖ / ‖v s‖) * h4 - v s * h5
  norm_eq s hs h1 := (h.norm_eq s hs (by simpa using h1)).symm
  norm_eq_cut i := (h.norm_eq_cut i).symm
  continuousAt s hs := (h.continuousAt s hs).neg
  tendsto_atBot := h.tendsto_atBot.neg
  tendsto_atTop := h.tendsto_atTop.neg
  tendsto_left i := (h.tendsto_left i).neg
  tendsto_right i := (h.tendsto_right i).neg
  sin_eq_zero i := by simpa using h.sin_eq_zero i

/-- **Rooms.**  If neither `u` nor `v` has a zero, the boundary stays between the slice where it
begins and a neighbouring one. -/
theorem exists_room (hm : 0 < m) (h : IsTurnLift u v m t Ψ a b) (hu : ∀ z ∈ upperHalf, u z ≠ 0)
    (hv : ∀ z ∈ upperHalf, v z ≠ 0) : ∃ σ : ℤˣ, ∀ i, ∀ s ∈ cutArc t i,
      σ * (∑ j ∈ Finset.Iio i, (b j - a j) + (Ψ s - a i)) ∈ Icc 0 (π / (2 * m)) := by
  obtain ⟨N, hN, -, hle⟩ := h.exists_turn hm hv
  obtain ⟨N', hN', -⟩ := h.symm.exists_turn hm hu
  obtain ⟨ψ, n, hn, -, -, hP, hbar, -⟩ := h.exists_barrier hv
  obtain ⟨ψ', n', hn', -, -, hP', hbar', -⟩ := h.symm.exists_barrier hu
  have h0 (I : Finset (Fin (k + 1))) : ∑ j ∈ I, (-b j - -a j) = -∑ j ∈ I, (b j - a j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h0, hN] at hN'
  have hN0 : (N : ℝ) = 0 := by
    have h1 : π * (N + N') = 0 := by linarith
    exact ((add_eq_zero_iff_of_nonneg N.cast_nonneg N'.cast_nonneg).1
      ((mul_eq_zero.1 h1).resolve_left pi_ne_zero)).1
  rw [hN0, mul_zero, zero_add] at hle
  set T : Fin (k + 1) → ℝ → ℝ := fun i s => ∑ j ∈ Finset.Iio i, (b j - a j) + (Ψ s - a i) with hT
  have key (i s) (hs : s ∈ cutArc t i) : ψ s = 2 * a 0 + 2 * π * n 0 + 2 * T i s ∧
      ψ' s = 2 * -a 0 + 2 * π * n' 0 - 2 * T i s := by
    have h1 := hP i
    have h2 := hP' i
    rw [h0] at h2
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)] at h1 h2
    rw [hn i s hs, hn' i s hs, hT]
    constructor <;> linarith
  obtain ⟨l, hl⟩ := exists_int_slice hm (n 0) 0 (h.sin_eq_zero 0).1
  obtain ⟨l', hl'⟩ := exists_int_slice hm (n' 0) 0 (h.symm.sin_eq_zero 0).1
  rw [Int.cast_zero, zero_mul, add_zero] at hl hl'
  by_cases h1 : ∃ i, ∃ s ∈ cutArc t i, T i s < 0
  · obtain ⟨i, s, hs, h1⟩ := h1
    refine ⟨-1, fun j r hr => ?_⟩
    suffices h2 : T j r ≤ 0 by
      have := (hle j r hr).1
      push_cast
      constructor <;> linarith
    by_contra! h2
    obtain ⟨h3, h4⟩ := key i s hs
    obtain ⟨h5, h6⟩ := key j r hr
    rcases le_total r s with h7 | h7
    · linarith [hbar _ l hl r s h7 (by linarith)]
    · linarith [hbar' _ l' hl' s r h7 (by linarith)]
  · push Not at h1
    refine ⟨1, fun i s hs => ?_⟩
    rw [Units.val_one, Int.cast_one, one_mul]
    exact ⟨h1 i s hs, (hle i s hs).2⟩

/-- The same if `u` has no zero. -/
theorem exists_sum_eq_neg (hm : 0 < m) (h : IsTurnLift u v m t Ψ a b)
    (hu : ∀ z ∈ upperHalf, u z ≠ 0) :
    ∃ N : ℕ, ∑ i, (b i - a i) = -(π * N) ∧ (N = 0 → ∀ z ∈ upperHalf, v z ≠ 0) ∧
      ∀ i, ∑ j ∈ Finset.Iic i, (b j - a j) ∈ Icc (-(π * N + π / (2 * m))) (π / (2 * m)) := by
  obtain ⟨N, hN, hN0, hi⟩ := h.symm.exists_sum_eq hm hu
  have h1 : ∀ s : Finset (Fin (k + 1)),
      ∑ j ∈ s, (-b j - -a j) = -∑ j ∈ s, (b j - a j) := fun s => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨N, by linarith [h1 Finset.univ], hN0, fun i => ?_⟩
  have h2 := hi i
  rw [h1] at h2
  exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

end IsTurnLift

end KnotContact
