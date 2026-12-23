/-
Turns of discs of the quadric with one boundary arc on the fibre over the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.EdgedPath
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Quotient

/-!
# Turns of discs with an edge on the fibre

The third coordinate of a doubled disc of the quadric takes the values `1` and `-1` an even number
of times, and these numbers bound the turns of the disc about the axis of the knot.

## Main definitions

* `KnotContact.passes α x`: how often the angle `x` has passed `α` more than its mirror image.
* `KnotContact.HasAngles m Q Λ Ψ θ`: angles of the torus over a knot near the axis.

## Main results

* `KnotContact.HasTurn.of_doubled`: half of the turn of a doubled function.
* `KnotContact.IsSineLift.exists_nat_of_doubled`: the zeros of a doubled function, counted by
  angles.
* `KnotContact.IsEdgedPath.exists_turns`: the turns of a disc with an edge on the fibre.
-/

open Filter Set Topology
open scoped ComplexConjugate

noncomputable section

namespace KnotContact

theorem HasArg.conj {z : ℂ} {r : ℝ} (h : HasArg z r) : HasArg (conj z) (-r) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]

/-- A function that is real on the boundary right of `x`, and less than `c`, makes half of the turn
round `c` that its double makes. -/
theorem HasTurn.of_doubled {f : ℂ → ℂ} {x c d : ℝ}
    (hf : ∀ y : ℝ, x ≤ y → (f y).im = 0 ∧ (f y).re < c)
    (h : HasTurn (fun s => doubled x f s - c) d) : HasTurn (fun s => f s - c) (d / 2) := by
  obtain ⟨ψ, hψ, hψf, X, hX, hY⟩ := h
  replace hψf (s : ℝ) : HasArg (doubled x f s - c) (ψ s) := hψf s
  have hreal {y : ℝ} (hy : x ≤ y) : f y - c = ((f y).re - c : ℝ) := by
    refine Complex.ext (by simp) ?_
    simp [(hf y hy).1]
  have hneg {s : ℝ} (hs : s ≤ 0) : doubled x f s = f (x - s ^ 2 : ℝ) := by
    simp [doubled, hs]
  have hconj (s : ℝ) : doubled x f (-s : ℝ) = conj (doubled x f s) := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · simp [doubled, h.le, h]
    · have := Complex.conj_eq_iff_im.2 (hf x le_rfl).1
      simpa [doubled] using this.symm
    · simp [doubled, h.le, h.not_ge]
  -- the argument of the double is symmetric
  have h0 : ∃ n : ℤ, ψ 0 = -ψ 0 + 2 * Real.pi * n := by
    refine (hψf 0).exists_eq_add ?_
    have h1 := (hψf 0).conj
    rwa [map_sub, Complex.conj_ofReal, ← hconj, neg_zero] at h1
  have hsym (s : ℝ) : ψ s + ψ (-s) = 2 * ψ 0 := by
    obtain ⟨n, hn⟩ := h0
    have h1 := HasArg.sub_eq_sub isPreconnected_univ (f := fun s : ℝ => doubled x f s - c)
      (φ := ψ) (ψ := fun s => 2 * ψ 0 - ψ (-s)) hψ.continuousOn (by fun_prop) (fun s _ => hψf s)
      (fun s _ => ?_) (mem_univ 0) (mem_univ s)
    · simp only [neg_zero] at h1
      linarith
    · have h2 := (hψf (-s)).conj
      rw [map_sub, Complex.conj_ofReal, hconj, Complex.conj_conj] at h2
      obtain ⟨ρ, hρ, h3⟩ := h2
      refine ⟨ρ, hρ, h3.trans ?_⟩
      have h4 : 2 * ψ 0 - ψ (-s) = -ψ (-s) + n * (2 * Real.pi) := by linarith
      rw [h4]
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hhalf : ψ 0 = X + d / 2 := by
    have h1 : Tendsto (fun s => ψ s + ψ (-s)) atTop (𝓝 (X + d + X)) :=
      hY.add (hX.comp tendsto_neg_atTop_atBot)
    have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun s => (hsym s).symm)
    linarith
  refine ⟨fun y => ψ (-√(x - y)), by fun_prop, fun y => ?_, X, ?_, ?_⟩
  · beta_reduce
    rcases le_total y x with hy | hy
    · have h1 := hψf (-√(x - y))
      rwa [hneg (neg_nonpos.2 (Real.sqrt_nonneg _)), neg_sq, Real.sq_sqrt (sub_nonneg.2 hy),
        sub_sub_cancel] at h1
    · have h1 := hψf 0
      rw [hneg le_rfl, zero_pow two_ne_zero, sub_zero, hreal le_rfl] at h1
      rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 hy), neg_zero, hreal hy]
      obtain ⟨ρ, hρ, h2⟩ := h1
      have h3 := sub_neg.2 (hf x le_rfl).2
      have h4 := sub_neg.2 (hf y hy).2
      refine ⟨((f y).re - c) / ((f x).re - c) * ρ, mul_pos (div_pos_of_neg_of_neg h4 h3) hρ, ?_⟩
      rw [Complex.ofReal_mul, mul_assoc, ← h2, ← Complex.ofReal_mul, div_mul_cancel₀ _ h3.ne]
  · refine hX.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp ?_))
    exact tendsto_atTop_add_const_left _ x tendsto_neg_atBot_atTop
  · rw [← hhalf]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 hy), neg_zero]

/-- A function on the line with a limit is bounded away from the values that it does not take. -/
theorem exists_le_norm_sub {f : ℝ → ℂ} {l a : ℂ} (hf : Continuous f) (hbot : Tendsto f atBot (𝓝 l))
    (htop : Tendsto f atTop (𝓝 l)) (h : ∀ s, f s ≠ a) (hl : l ≠ a) :
    ∃ δ > 0, ∀ s, δ ≤ ‖f s - a‖ := by
  have hl' : 0 < ‖l - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hl)
  have h1 : Tendsto (fun s => ‖f s - a‖) (cocompact ℝ) (𝓝 ‖l - a‖) := by
    rw [cocompact_eq_atBot_atTop]
    exact ((hbot.sup htop).sub_const a).norm
  obtain ⟨x, hx⟩ := Continuous.exists_forall_le' (f := fun s => min ‖f s - a‖ (‖l - a‖ / 2))
    (by fun_prop) 0 (by
      filter_upwards [h1.eventually_const_lt (half_lt_self hl')] with s hs
      rw [min_eq_right hs.le]
      exact min_le_right _ _)
  exact ⟨_, lt_min (norm_pos_iff.2 (sub_ne_zero.2 (h x))) (half_pos hl'),
    fun s => (hx s).trans (min_le_left _ _)⟩

/-- **Half of the turns.**  A function that is real on the boundary right of `x`, and at most one,
takes values near one half as often as its double takes the value one. -/
theorem IsSineLift.exists_nat_of_doubled {Z : ℂ → ℂ} {x : ℝ} {l : ℂ} (hZ : IsHalfPlaneFun Z l)
    (hreal : ∀ y : ℝ, x ≤ y → (Z y).im = 0 ∧ (Z y).re ≤ 1) {k : ℕ} {t : Fin k → ℝ} {θ : ℝ → ℂ}
    {a b : Fin (k + 1) → ℂ} (h : IsSineLift (doubled x Z) t θ a b) {α : ℝ}
    (hα : α ∈ Ioc 0 (Real.pi / 2))
    (hc : ∀ s, (∀ i, s ≠ t i) → Real.sin α ≤ |Real.sin (θ s).re| →
      (θ s).im * Real.sin (θ s).re < 0)
    (ha : ∀ i, |Real.sin (a i).re| ≠ Real.sin α ∧
      (Real.sin α ≤ |Real.sin (a i).re| → (a i).im * Real.sin (a i).re < 0))
    (hb : ∀ i, |Real.sin (b i).re| ≠ Real.sin α) :
    ∃ N : ℕ, ∑ i, (⌊((b i).re - α) / (2 * Real.pi)⌋ - ⌊((a i).re - α) / (2 * Real.pi)⌋) = 2 * N ∧
      (N = 0 → ∀ z ∈ upperHalf, doubled x Z z ≠ 1) ∧
      ∃ δ > 0, (∀ y ≤ x, δ ≤ ‖Z y - 1‖) ∧ δ ≤ ‖l - 1‖ ∧
        ∀ δ' ∈ Ioo 0 δ, HasTurn (fun y => Z y - (1 + δ' : ℝ)) (2 * Real.pi * N) := by
  obtain ⟨N', hN', hturn, hzero⟩ := h.exists_nat_one hα hc ha hb
  have hcont : Continuous fun s : ℝ => doubled x Z s :=
    h.continuousOn.comp_continuous Complex.continuous_ofReal ofReal_mem_upperHalf
  have hlow {y : ℝ} (hy : y ≤ x) : doubled x Z (-√(x - y) : ℝ) = Z y := by
    rw [doubled, if_pos (by simp), ← Complex.ofReal_pow, neg_sq, Real.sq_sqrt (sub_nonneg.2 hy),
      ← Complex.ofReal_sub, sub_sub_cancel]
  have hbot := h.tendsto.comp (tendsto_ofReal_cocompact tendsto_abs_atBot_atTop)
  have htop := h.tendsto.comp (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop)
  have hl : Complex.sin (a 0) = l := by
    refine tendsto_nhds_unique (hbot.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_neg_atBot_atTop))))
      (hZ.tendsto_atBot.congr' ?_)
    filter_upwards [eventually_le_atBot x] with y hy using (hlow hy).symm
  rw [hl] at hbot htop
  have hl1 : l ≠ 1 := by
    have h1 := sin_ne_ofReal (r := 1) (Real.sin_pos_of_pos_of_lt_pi hα.1 (by
      linarith [hα.2, Real.pi_pos])) (ha 0).2 ⟨Real.sin_le_one α, le_rfl⟩
    rwa [hl, Complex.ofReal_one] at h1
  obtain ⟨δ, hδ, hδ'⟩ := exists_le_norm_sub hcont hbot htop (fun s hs => by
    obtain ⟨ψ, -, hψ, -⟩ := hturn
    exact (hψ s).ne_zero (sub_eq_zero.2 hs)) hl1
  have hlδ : δ ≤ ‖l - 1‖ := ge_of_tendsto ((hbot.sub_const 1).norm) (.of_forall hδ')
  have hlow' (y : ℝ) (hy : y ≤ x) : δ ≤ ‖Z y - 1‖ := hlow hy ▸ hδ' _
  have key {δ' : ℝ} (h1 : δ' ∈ Ioo 0 δ) :
      HasTurn (fun y => Z y - (1 + δ' : ℝ)) (2 * Real.pi * N' / 2) := by
    have hseg {w : ℂ} (hw : δ ≤ ‖w - 1‖) : w ∉ segment ℝ ((1 + δ' : ℝ) : ℂ) 1 := fun h2 => by
      have h3 := (convex_closedBall (1 : ℂ) δ').segment_subset (by simp [abs_of_pos h1.1])
        (by simp [h1.1.le]) h2
      rw [mem_closedBall_iff_norm] at h3
      exact (hw.trans h3).not_gt h1.2
    refine HasTurn.of_doubled (fun y hy => ⟨(hreal y hy).1, ?_⟩) (HasTurn.of_segment hcont hbot htop
      (fun s => hseg (hδ' s)) (hseg hlδ) (by simpa using hturn))
    linarith [(hreal y hy).2, h1.1]
  have hne {w : ℂ} (hw : δ ≤ ‖w - 1‖) : w - (1 + δ / 2 : ℝ) ≠ 0 := fun h1 => by
    rw [sub_eq_zero.1 h1, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le] at hw
    linarith
  obtain ⟨N, hN, -⟩ := exists_nat_hasTurn (f := fun z => Z z - (1 + δ / 2 : ℝ))
    (hZ.continuousOn.sub continuousOn_const) (hZ.differentiableOn.sub_const _)
    (hZ.tendsto.sub_const _) (hne hlδ) fun s => by
      rcases le_total s x with hs | hs
      · exact hne (hlow' s hs)
      · intro h1
        have h2 := congrArg Complex.re (sub_eq_zero.1 h1)
        rw [Complex.ofReal_re] at h2
        linarith [(hreal s hs).2]
  have h1 := (key (δ' := δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).eq hN
  have h2 : (N' : ℝ) = 2 * N := by
    have := Real.pi_pos
    field_simp at h1
    linarith
  refine ⟨N, by rw [hN']; exact_mod_cast h2, fun h3 => hzero (by rw [h3] at h2; exact_mod_cast h2),
    δ, hδ, hlow', hlδ, fun δ' h3 => ?_⟩
  have h4 := key h3
  rwa [h2, show 2 * Real.pi * (2 * N : ℝ) / 2 = 2 * Real.pi * N by ring] at h4

namespace IsEdgedPath

variable {w : ℂ → Fin 3 → ℂ} {l : ℕ} {x : Fin (l + 1) → ℝ} {Q : (Fin 3 → ℝ) → Fin 3 → ℂ}
  {lift : ℝ → Fin 3 → ℝ} {s t : Fin (l + 1) → Fin 3 → ℝ} (h : IsEdgedPath w x Q lift s t)
include h

/-- The turns of the arcs from a function that has norm one on the edge, and twice the angle `Φ` as
its argument on the other arcs. -/
theorem exists_sums {m : ℕ} (hm : 0 < m) {g : ℂ → ℂ} {p : ℂ} {M : ℕ} (hg : IsHalfPlaneFun g p)
    (hgt : HasTurn (fun y => g y) (2 * Real.pi * M))
    (hg1 : ∀ y : ℝ, x (Fin.last l) < y → ‖g y‖ = 1) {Φ θ : (Fin 3 → ℝ) → ℝ} (hΦ : Continuous Φ)
    (hΦθ : ∀ v, |Φ v - θ v| ≤ |Real.sin (2 * m * θ v)| / (4 * m))
    (hQ : ∀ (y : ℝ) (v), w y = Q v →
      HasArg (g y) (2 * Φ v) ∧ (Real.sin (2 * m * θ v) = 0 → ‖g y‖ = 1))
    (hst : ∀ j, Real.sin (2 * m * θ (s j)) = 0 ∧ Real.sin (2 * m * θ (t j)) = 0) :
    (∀ i j, -(Real.pi / (2 * m)) ≤ ∑ l ∈ Finset.Icc i j, (θ (t l) - θ (s l))) ∧
      (∀ i, ∑ j ∈ Finset.Iic i, (θ (t j) - θ (s j)) ≤ Real.pi * M + Real.pi / (2 * m)) ∧
      ∀ i, ∀ y ∈ cutArc x i.castSucc,
        ∑ j ∈ Finset.Iio i, (θ (t j) - θ (s j)) + (Φ (lift y) - θ (s i)) ∈
          Icc (-(Real.pi / (2 * m))) (∑ j, (θ (t j) - θ (s j)) + Real.pi / (2 * m)) := by
  obtain ⟨ψ, hψ, hψg, X, hX, hY⟩ := hgt
  have hΦ' (v) := eq_of_sin_eq_zero_of_abs_sub_le hm (hΦθ v)
  have hle (i) : x i ≤ x (Fin.last l) := h.strictMono.monotone (Fin.le_last i)
  -- slices
  have hslice {a b : ℝ} {n : ℤ} (hb : Real.sin (2 * m * b) = 0)
      (hab : a = 2 * b + 2 * Real.pi * n) :
      Real.sin (2 * m * (a / 2)) = 0 := by
    rw [hab, show 2 * m * ((2 * b + 2 * Real.pi * n) / 2) =
      2 * m * b + (m * n : ℤ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi, hb]
  have hlift := (h.toIsLeftPath.comp hΦ)
  simp only [(hΦ' _).1 (hst _).1, (hΦ' _).1 (hst _).2] at hlift
  have hp : ‖p‖ = 1 := by
    refine tendsto_nhds_unique hg.tendsto_atTop.norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (x (Fin.last l))] with y hy using (hg1 y hy).symm
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  have hX' : ∃ n : ℤ, X = 2 * θ (s 0) + 2 * Real.pi * n := by
    have hlim {φ : ℝ → ℝ} {c : ℝ} (hφ : Tendsto φ atBot (𝓝 c))
        (h1 : ∀ᶠ y : ℝ in atBot, HasArg (g y) (φ y)) : HasArg p c := by
      refine .of_norm_eq hp0 (tendsto_nhds_unique hg.tendsto_atBot (Tendsto.congr' (h1.mono
        fun y hy => hy.norm_eq.symm) ?_))
      exact ((Complex.continuous_ofReal.tendsto _).comp hg.tendsto_atBot.norm).mul
        ((Complex.continuous_exp.tendsto _).comp
          (((Complex.continuous_ofReal.tendsto _).comp hφ).mul_const _))
    refine (hlim hX (.of_forall hψg)).exists_eq_add (hlim (hlift.tendsto_atBot.const_mul 2) ?_)
    filter_upwards [eventually_lt_atBot (x (Fin.last l)),
      eventually_all.2 fun i => eventually_ne_atBot (x i)] with y hy hy' using
      (hQ _ _ (h.eq y hy hy')).1
  have hturn : IsTurnLift g (fun _ => 1) m x
      (fun y => if y < x (Fin.last l) then Φ (lift y) else ψ y / 2)
      (Fin.snoc (fun j => θ (s j)) (ψ (x (Fin.last l)) / 2) : Fin (l + 2) → ℝ)
      (Fin.snoc (fun j => θ (t j)) ((X + 2 * Real.pi * M) / 2) : Fin (l + 2) → ℝ) := by
    have hlow {y : ℝ} (hy : ∀ i, y ≠ x i) (hy' : y < x (Fin.last l)) := hQ y _ (h.eq y hy' hy)
    have hhigh {y : ℝ} (hy : ∀ i, y ≠ x i) (hy' : ¬ y < x (Fin.last l)) : x (Fin.last l) < y :=
      (not_lt.1 hy').lt_of_ne' (hy _)
    have heq {F : Filter ℝ} {c : ℝ} (hF : ∀ᶠ y in F, y < x (Fin.last l))
        (h1 : Tendsto (fun y => Φ (lift y)) F (𝓝 c)) : Tendsto
          (fun y => if y < x (Fin.last l) then Φ (lift y) else ψ y / 2) F (𝓝 c) :=
      h1.congr' (hF.mono fun y hy => (if_pos hy).symm)
    have heq' {F : Filter ℝ} {c : ℝ} (hF : ∀ᶠ y in F, x (Fin.last l) < y)
        (h1 : Tendsto (fun y => ψ y / 2) F (𝓝 c)) : Tendsto
          (fun y => if y < x (Fin.last l) then Φ (lift y) else ψ y / 2) F (𝓝 c) :=
      h1.congr' (hF.mono fun y hy => (if_neg hy.not_gt).symm)
    exact {
      strictMono := h.strictMono
      continuousOn := ⟨hg.continuousOn, continuousOn_const⟩
      differentiableOn := ⟨hg.differentiableOn, differentiableOn_const 1⟩
      exists_tendsto := ⟨p, 1, hp0, by rw [hp, norm_one], hg.tendsto, tendsto_const_nhds⟩
      ne_zero := fun y => ⟨(hψg y).ne_zero, one_ne_zero⟩
      eq := fun y hy => by
        rw [norm_one, div_one, mul_one]
        split_ifs with h1
        · have h2 := (hlow hy h1).1.norm_eq
          push_cast at h2
          exact h2
        · have h2 := (hψg y).norm_eq
          rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_div_cancel₀ _ (two_ne_zero)]
          exact h2
      norm_eq := fun y hy h0 => by
        rw [norm_one]
        split_ifs at h0 with h1
        · exact (hlow hy h1).2 ((hΦ' _).2 h0)
        · exact hg1 y (hhigh hy h1)
      norm_eq_cut := fun i => by
        rw [norm_one]
        exact (hQ _ _ (h.eq_cut i)).2 (hst i).2
      continuousAt := fun y hy => by
        rcases lt_or_gt_of_ne (hy (Fin.last l)) with h1 | h1
        · rw [ContinuousAt, if_pos h1]
          exact heq (eventually_lt_nhds h1) (hlift.continuousAt y h1 hy)
        · rw [ContinuousAt, if_neg h1.not_gt]
          exact heq' (eventually_gt_nhds h1) ((hψ.div_const 2).tendsto y)
      tendsto_atBot := heq (eventually_lt_atBot _) hlift.tendsto_atBot
      tendsto_atTop := by
        rw [Fin.snoc_last]
        exact heq' (eventually_gt_atTop _) (hY.div_const 2)
      tendsto_left := fun i => by
        rw [Fin.snoc_castSucc]
        exact heq (by
          filter_upwards [self_mem_nhdsWithin] with y (hy : y < x i) using hy.trans_le (hle i))
          (hlift.tendsto_left i)
      tendsto_right := fun i => by
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.snoc_last]
          exact heq' self_mem_nhdsWithin
            (((hψ.div_const 2).tendsto _).mono_left nhdsWithin_le_nhds)
        | cast i =>
          rw [Fin.succ_castSucc, Fin.snoc_castSucc]
          exact heq (nhdsWithin_le_nhds (eventually_lt_nhds
            (h.strictMono (Fin.castSucc_lt_last i)))) (hlift.tendsto_right i)
      sin_eq_zero := fun i => by
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last, Fin.snoc_last]
          obtain ⟨n, hn⟩ := (hψg _).exists_eq_add (hQ _ _ (h.eq_cut (Fin.last l))).1
          rw [(hΦ' _).1 (hst _).2] at hn
          refine ⟨hslice (hst _).2 hn, ?_⟩
          obtain ⟨n, hn⟩ := hX'
          exact hslice (n := n + M) (hst 0).1 (by rw [hn]; push_cast; ring)
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hst i }
  have hone : ∀ z ∈ upperHalf, (1 : ℂ) ≠ 0 := fun _ _ => one_ne_zero
  have hsum (S : Finset (Fin (l + 1))) : ∑ j ∈ S.map Fin.castSuccEmb,
      ((Fin.snoc (fun j => θ (t j)) ((X + 2 * Real.pi * M) / 2) : Fin (l + 2) → ℝ) j -
        (Fin.snoc (fun j => θ (s j)) (ψ (x (Fin.last l)) / 2) : Fin (l + 2) → ℝ) j) =
      ∑ j ∈ S, (θ (t j) - θ (s j)) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by simp
  obtain ⟨N, hN, -, hN'⟩ := hturn.exists_sum_eq hm hone
  have hNM : (N : ℝ) = M := by
    have h1 := hturn.hasTurn.eq (e := 2 * Real.pi * M)
      ⟨ψ, hψ, fun y => by simpa using hψg y, X, hX, hY⟩
    rw [hN] at h1
    have := Real.pi_pos
    field_simp at h1
    exact h1
  refine ⟨fun i j => ?_, fun i => ?_, fun i y hy => ?_⟩
  · have h1 := hturn.neg_le_sum_Icc hm hone i.castSucc j.castSucc
    rwa [← Fin.map_castSuccEmb_Icc, hsum] at h1
  · have h1 := (hN' i.castSucc).2
    rwa [← Fin.map_castSuccEmb_Iic, hsum, hNM] at h1
  · obtain ⟨_, -, -, h1⟩ := hturn.exists_turn hm hone
    have h2 := (h1 i.castSucc y hy).1
    have h3 := hturn.le_sum_Iic hm hone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)) hy
    have h4 := hy i
    rw [if_neg (lt_irrefl _)] at h4
    rw [← Fin.map_castSuccEmb_Iio, hsum, if_pos (h4.trans_le (hle i)), Fin.snoc_castSucc] at h2 h3
    rw [← Fin.map_castSuccEmb_Iic, hsum, ← Fin.top_eq_last, Finset.Iic_top] at h3
    exact ⟨h2, h3⟩

end IsEdgedPath

theorem doubled_neg (c : ℝ) (f : ℂ → ℂ) : doubled c (fun z => -f z) = fun z => -doubled c f z := by
  funext z
  unfold doubled
  split_ifs <;> simp

/-- A sum over the arcs of a doubled path. -/
theorem sum_doubledEnd {E : Type*} (F : E → ℤ) (σ : E → E) {l : ℕ} (a b : Fin (l + 1) → E) :
    ∑ i, (F (doubledEnd σ b a i) - F (doubledEnd σ a b i)) =
      ∑ j, (F (b j) - F (σ (b j)) - (F (a j) - F (σ (a j)))) := by
  have h1 := Fin.sum_univ_add (a := l + 1) (b := l + 1)
    fun i => F (doubledEnd σ b a i) - F (doubledEnd σ a b i)
  simp only [doubledEnd_castAdd, doubledEnd_natAdd] at h1
  refine h1.trans ?_
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (l + 1) => F (σ (a i.rev)) - F (σ (b i.rev))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  ring

/-- How often the angle `x` has passed `α` more than its mirror image. -/
def passes (α x : ℝ) : ℤ := ⌊(x - α) / (2 * Real.pi)⌋ - ⌊(Real.pi - x - α) / (2 * Real.pi)⌋

/-- The map `Q` of the torus to the quadric has angles.  Its third coordinate is the sine of `Λ`,
which is on the other side of the real line where its own sine is not small.  The quotient of the
two other coordinates has the argument `2 Ψ`, which differs from `2 θ` by less than a slice, and
agrees with it at the slices. -/
structure HasAngles (m : ℕ) (Q : (Fin 3 → ℝ) → Fin 3 → ℂ) (Λ : (Fin 3 → ℝ) → ℂ)
    (Ψ θ : (Fin 3 → ℝ) → ℝ) : Prop where
  continuous : Continuous Λ ∧ Continuous Ψ
  eq_sin : ∀ v, Q v 2 = Complex.sin (Λ v)
  im_mul_sin_neg : ∀ v, 1 / 2 ≤ |Real.sin (Λ v).re| → (Λ v).im * Real.sin (Λ v).re < 0
  ne_zero : ∀ v, Q v 0 + Q v 1 * Complex.I ≠ 0 ∧ Q v 0 - Q v 1 * Complex.I ≠ 0
  eq_exp : ∀ v, Q v 0 + Q v 1 * Complex.I = (‖Q v 0 + Q v 1 * Complex.I‖ /
    ‖Q v 0 - Q v 1 * Complex.I‖ : ℝ) * (Q v 0 - Q v 1 * Complex.I) *
      Complex.exp (2 * Ψ v * Complex.I)
  abs_sub_le : ∀ v, |Ψ v - θ v| ≤ |Real.sin (2 * m * θ v)| / (4 * m)
  norm_eq : ∀ v, Real.sin (2 * m * θ v) = 0 →
    ‖Q v 0 + Q v 1 * Complex.I‖ = ‖Q v 0 - Q v 1 * Complex.I‖

namespace IsEdgedPath

variable {w : ℂ → Fin 3 → ℂ} {l : ℕ} {x : Fin (l + 1) → ℝ} {Q : (Fin 3 → ℝ) → Fin 3 → ℂ}
  {lift : ℝ → Fin 3 → ℝ} {s t : Fin (l + 1) → Fin 3 → ℝ} (h : IsEdgedPath w x Q lift s t)
include h

/-- **The turns of a disc with an edge on the fibre.** -/
theorem exists_turns {m : ℕ} (hm : 0 < m) (hw : ∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1)
    {Λ : (Fin 3 → ℝ) → ℂ} {Ψ θ : (Fin 3 → ℝ) → ℝ} (hA : HasAngles m Q Λ Ψ θ)
    (hst : ∀ j, Real.sin (2 * m * θ (s j)) = 0 ∧ Real.sin (2 * m * θ (t j)) = 0) {q : ℝ}
    (hq : q ∈ Ioo (1 / 2) 1)
    (hne : ∀ j, |Real.sin (Λ (s j)).re| ≠ q ∧ |Real.sin (Λ (t j)).re| ≠ q) :
    ∃ N N' : ℕ, ∑ j, (passes (Real.arcsin q) (Λ (t j)).re - passes (Real.arcsin q) (Λ (s j)).re) =
        2 * N ∧
      ∑ j, (passes (Real.arcsin q) (-(Λ (t j)).re) - passes (Real.arcsin q) (-(Λ (s j)).re)) =
        2 * N' ∧
      (N + N' = 0 → ∀ z ∈ upperHalf, doubled (x (Fin.last l)) (fun z => w z 2) z ^ 2 ≠ 1) ∧
      (N + N' ≤ 1 → ∃ (σ : ℤˣ) (M : ℕ), M ≤ N + N' ∧
        (∀ i j, -(Real.pi / (2 * m)) ≤ σ * ∑ l ∈ Finset.Icc i j, (θ (t l) - θ (s l))) ∧
        (∀ i, σ * ∑ j ∈ Finset.Iic i, (θ (t j) - θ (s j)) ≤ Real.pi * M + Real.pi / (2 * m)) ∧
        ∀ i, ∀ y ∈ cutArc x i.castSucc,
          σ * (∑ j ∈ Finset.Iio i, (θ (t j) - θ (s j)) + (Ψ (lift y) - θ (s i))) ∈
            Icc (-(Real.pi / (2 * m))) (σ * ∑ j, (θ (t j) - θ (s j)) + Real.pi / (2 * m))) := by
  have hα : Real.sin (Real.arcsin q) = q := Real.sin_arcsin (by linarith [hq.1]) hq.2.le
  have hα' : Real.arcsin q ∈ Ioc 0 (Real.pi / 2) :=
    ⟨Real.arcsin_pos.2 (by linarith [hq.1]), Real.arcsin_le_pi_div_two q⟩
  have hs := h.isSineLift hA.continuous.1 hA.eq_sin
  set c := x (Fin.last l) with hc
  have hquad {y : ℂ} (hy : y ∈ upperHalf) : (w y 0 + w y 1 * Complex.I) *
      (w y 0 - w y 1 * Complex.I) = 1 - w y 2 ^ 2 := by
    have h1 := hw y hy
    rw [Fin.sum_univ_three] at h1
    linear_combination h1 - w y 1 ^ 2 * Complex.I_sq
  -- the edge is real
  have hreal (y : ℝ) (hy : c ≤ y) : w y 0 - w y 1 * Complex.I =
      conj (w y 0 + w y 1 * Complex.I) ∧ (w y 2).im = 0 ∧ |(w y 2).re| ≤ 1 := by
    have h1 (i) := h.im_eq_zero y hy i
    have h2 (i) : w y i = (w y i).re := Complex.ext rfl (by simpa using h1 i)
    refine ⟨?_, h1 2, ?_⟩
    · rw [h2 0, h2 1]
      simp [sub_eq_add_neg]
    · have h3 := hw y (ofReal_mem_upperHalf y)
      rw [Fin.sum_univ_three, h2 0, h2 1, h2 2] at h3
      have h4 : (w y 0).re ^ 2 + (w y 1).re ^ 2 + (w y 2).re ^ 2 = 1 := by exact_mod_cast h3
      exact abs_le_one_iff_mul_self_le_one.2
        (by nlinarith [sq_nonneg (w y 0).re, sq_nonneg (w y 1).re])
  have hZ : IsHalfPlaneFun (fun z => w z 2) (Q (s 0) 2) :=
    ⟨(continuous_apply 2).comp_continuousOn h.continuousOn,
      differentiableOn_pi.1 h.differentiableOn 2,
      ((continuous_apply 2).tendsto _).comp h.tendsto⟩
  -- the angles of the doubled disc
  have hσ (a : ℂ) : Real.sin (Real.pi - conj a : ℂ).re = Real.sin a.re ∧
      (Real.pi - conj a : ℂ).im = a.im := by
    refine ⟨?_, by simp⟩
    rw [Complex.sub_re, Complex.ofReal_re, Complex.conj_re, Real.sin_pi_sub]
  have hend {a b : Fin (l + 1) → Fin 3 → ℝ} {P : ℂ → Prop} (hP : ∀ z, P z → P (Real.pi - conj z))
      (ha : ∀ j, P (Λ (a j))) (hb : ∀ j, P (Λ (b j))) (i) :
      P (doubledEnd (fun a : ℂ => Real.pi - conj a) (fun j => Λ (a j)) (fun j => Λ (b j)) i) := by
    induction i using Fin.addCases (m := l + 1) (n := l + 1) with
    | left i => exact doubledEnd_castAdd i ▸ ha i
    | right i => exact doubledEnd_natAdd i ▸ hP _ (hb _)
  have hpath (y : ℝ) (h1 : 1 / 2 ≤ |Real.sin (doubledPath c (fun a : ℂ => Real.pi - conj a)
      (fun y => Λ (lift y)) y).re|) : (doubledPath c (fun a : ℂ => Real.pi - conj a)
        (fun y => Λ (lift y)) y).im * Real.sin (doubledPath c (fun a : ℂ => Real.pi - conj a)
          (fun y => Λ (lift y)) y).re < 0 := by
    unfold doubledPath at h1 ⊢
    split_ifs at h1 ⊢
    · exact hA.im_mul_sin_neg _ h1
    · rw [(hσ _).1] at h1
      rw [(hσ _).1, (hσ _).2]
      exact hA.im_mul_sin_neg _ h1
  have hpass (F : ℂ → ℤ) (G : ℝ → ℤ) (hF : ∀ z, F z = G z.re) : ∑ i,
      (F (doubledEnd (fun a : ℂ => Real.pi - conj a) (fun j => Λ (t j)) (fun j => Λ (s j)) i) -
        F (doubledEnd (fun a : ℂ => Real.pi - conj a) (fun j => Λ (s j)) (fun j => Λ (t j)) i)) =
      ∑ j, (G (Λ (t j)).re - G (Real.pi - (Λ (t j)).re) -
        (G (Λ (s j)).re - G (Real.pi - (Λ (s j)).re))) := by
    rw [sum_doubledEnd]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hF]
  have hP (v : Fin 3 → ℝ) (h1 : |Real.sin (Λ v).re| ≠ q) : |Real.sin (Λ v).re| ≠ q ∧
      (q ≤ |Real.sin (Λ v).re| → (Λ v).im * Real.sin (Λ v).re < 0) :=
    ⟨h1, fun h2 => hA.im_mul_sin_neg v (hq.1.le.trans h2)⟩
  have hP' (z : ℂ) (h1 : |Real.sin z.re| ≠ q ∧ (q ≤ |Real.sin z.re| → z.im * Real.sin z.re < 0)) :
      |Real.sin (Real.pi - conj z : ℂ).re| ≠ q ∧ (q ≤ |Real.sin (Real.pi - conj z : ℂ).re| →
        (Real.pi - conj z : ℂ).im * Real.sin (Real.pi - conj z : ℂ).re < 0) := by
    rwa [(hσ z).1, (hσ z).2]
  have hends := hend hP' (fun j => hP _ (hne j).1) fun j => hP _ (hne j).2
  have hendt := hend hP' (fun j => hP _ (hne j).2) fun j => hP _ (hne j).1
  obtain ⟨N, hN, hN0, δ, hδ, hNδ, hlδ, hNt⟩ := hs.exists_nat_of_doubled hZ
    (fun y hy => ⟨(hreal y hy).2.1, (abs_le.1 (hreal y hy).2.2).2⟩) hα'
    (fun y hy h1 => hpath y (by rw [hα] at h1; linarith [hq.1]))
    (fun i => by rw [hα]; exact hends i) fun i => by rw [hα]; exact (hendt i).1
  obtain ⟨N', hN', hN0', δ', hδ', hNδ', hlδ', hNt'⟩ :=
    (doubled_neg c (fun z => w z 2) ▸ hs.neg).exists_nat_of_doubled (Z := fun z => -w z 2)
      ⟨hZ.continuousOn.neg, hZ.differentiableOn.neg, hZ.tendsto.neg⟩
      (fun y hy => ⟨by simpa using (hreal y hy).2.1, by
        rw [Complex.neg_re]; linarith [(abs_le.1 (hreal y hy).2.2).1]⟩) hα'
      (fun y hy h1 => by simpa using hpath y (by simp [hα] at h1; linarith [hq.1]))
      (fun i => by rw [hα]; simpa using hends i) fun i => by rw [hα]; simpa using (hendt i).1
  refine ⟨N, N', ?_, ?_, fun h1 z hz h2 => ?_, fun h1 => ?_⟩
  · rw [← hN]
    exact (hpass (fun z => ⌊(z.re - Real.arcsin q) / (2 * Real.pi)⌋)
      (fun y => ⌊(y - Real.arcsin q) / (2 * Real.pi)⌋) fun _ => rfl).symm
  · rw [← hN']
    refine Eq.trans ?_ (hpass (fun z => ⌊((-z).re - Real.arcsin q) / (2 * Real.pi)⌋)
      (fun y => ⌊(-y - Real.arcsin q) / (2 * Real.pi)⌋) fun _ => rfl).symm
    have h1 (y : ℝ) : passes (Real.arcsin q) (-y) = ⌊(-y - Real.arcsin q) / (2 * Real.pi)⌋ -
        ⌊(-(Real.pi - y) - Real.arcsin q) / (2 * Real.pi)⌋ - 1 := by
      rw [passes, show (Real.pi - -y - Real.arcsin q) / (2 * Real.pi) =
        (-(Real.pi - y) - Real.arcsin q) / (2 * Real.pi) + 1 by field_simp; ring,
        Int.floor_add_one]
      ring
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1, h1]
    ring
  · obtain ⟨rfl, rfl⟩ : N = 0 ∧ N' = 0 := by omega
    rcases sq_eq_one_iff.1 h2 with h3 | h3
    · exact hN0 rfl z hz h3
    · refine hN0' rfl z hz ((congrFun (doubled_neg _ _) z).trans ?_)
      rw [h3, neg_neg]
  set ε := min δ δ' with hε
  have hε0 : 0 < ε := lt_min hδ hδ'
  have hneg (z : ℂ) : ‖-z - 1‖ = ‖z + 1‖ := by rw [← norm_neg]; congr 1; ring
  have hu : Continuous fun a : Fin 3 → ℂ => a 0 + a 1 * Complex.I := by fun_prop
  have hv : Continuous fun a : Fin 3 → ℂ => a 0 - a 1 * Complex.I := by fun_prop
  have hd (i) := differentiableOn_pi.1 h.differentiableOn i
  obtain ⟨g, M, hM, hg, hg', hg0, hg1, hgt, hguv⟩ := exists_quotient
    (u := fun z => w z 0 + w z 1 * Complex.I) (v := fun z => w z 0 - w z 1 * Complex.I)
    (Z := fun z => w z 2) (c := (1 + ε / 2 : ℝ)) (I := Ioi c) (δ := ε)
    ⟨hu.comp_continuousOn h.continuousOn, hv.comp_continuousOn h.continuousOn, hZ.continuousOn⟩
    ⟨(hd 0).add ((hd 1).mul_const _), (hd 0).sub ((hd 1).mul_const _), hd 2⟩
    ⟨(hu.tendsto _).comp h.tendsto, (hv.tendsto _).comp h.tendsto, hZ.tendsto⟩
    (fun z hz => hquad hz) isOpen_Ioi (fun y hy => ⟨(hreal y hy.le).1, (hreal y hy.le).2.1⟩)
    (fun y hy => ⟨(min_le_left _ _).trans (hNδ y (not_lt.1 hy)),
      (min_le_right _ _).trans (hneg (w y 2) ▸ hNδ' y (not_lt.1 hy))⟩)
    ⟨(min_le_left _ _).trans hlδ, (min_le_right _ _).trans (hneg (Q (s 0) 2) ▸ hlδ')⟩
    (by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hε0).le]
      exact half_lt_self hε0)
    (fun _ => by
      rw [Complex.ofReal_re]
      linarith)
    (hNt _ ⟨half_pos hε0, (half_lt_self hε0).trans_le (min_le_left _ _)⟩)
    (hNt' _ ⟨half_pos hε0, (half_lt_self hε0).trans_le (min_le_right _ _)⟩) h1
  have hlim {a b : (Fin 3 → ℂ) → ℂ} (ha : Continuous a) (hb : Continuous b) (hb0 : b (Q (s 0)) ≠ 0)
      (h2 : ∀ z ∈ upperHalf, g z * b (w z) = a (w z)) :
      IsHalfPlaneFun g (a (Q (s 0)) / b (Q (s 0))) := by
    have h3 := (hb.tendsto _).comp h.tendsto
    refine ⟨hg, hg', (((ha.tendsto _).comp h.tendsto).div h3 hb0).congr' ?_⟩
    filter_upwards [h3.eventually_ne hb0, mem_inf_of_right (mem_principal_self _)] with z hz hz'
    exact (div_eq_iff hz).2 (h2 z hz').symm
  have harg (v) : HasArg ((Q v 0 + Q v 1 * Complex.I) / (Q v 0 - Q v 1 * Complex.I)) (2 * Ψ v) := by
    refine ⟨_, div_pos (norm_pos_iff.2 (hA.ne_zero v).1) (norm_pos_iff.2 (hA.ne_zero v).2), ?_⟩
    rw [div_eq_iff (hA.ne_zero v).2, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_right_comm]
    exact hA.eq_exp v
  rcases hguv with h2 | h2
  · obtain ⟨h3, h4, h5⟩ := h.exists_sums hm (hlim hu hv (hA.ne_zero _).2 h2) hgt hg1 hA.continuous.2
      hA.abs_sub_le (fun y v hyv => by
        have h3 := h2 y (ofReal_mem_upperHalf y)
        rw [hyv] at h3
        have h4 := eq_div_of_mul_eq (hA.ne_zero v).2 h3
        exact ⟨h4 ▸ harg v, fun h5 => by rw [h4, norm_div, hA.norm_eq v h5,
          div_self (norm_ne_zero_iff.2 (hA.ne_zero v).2)]⟩) hst
    exact ⟨1, M, hM, by simpa using h3, by simpa using h4, by simpa using h5⟩
  · obtain ⟨h3, h4, h6⟩ := h.exists_sums hm (hlim hv hu (hA.ne_zero _).1 h2) hgt hg1
      (Φ := fun v => -Ψ v) (θ := fun v => -θ v) hA.continuous.2.neg
      (fun v => by
        have h3 := hA.abs_sub_le v
        rw [← neg_sub', abs_neg, mul_neg, Real.sin_neg, abs_neg]
        exact h3) (fun y v hyv => by
        have h3 := h2 y (ofReal_mem_upperHalf y)
        rw [hyv] at h3
        have h4 := eq_div_of_mul_eq (hA.ne_zero v).1 h3
        refine ⟨?_, fun h5 => by rw [h4, norm_div, hA.norm_eq v (by simpa using h5),
          div_self (norm_ne_zero_iff.2 (hA.ne_zero v).2)]⟩
        obtain ⟨ρ, hρ, h5⟩ := harg v
        refine ⟨ρ⁻¹, inv_pos.2 hρ, ?_⟩
        rw [h4, ← inv_div, h5, mul_inv, ← Complex.exp_neg, Complex.ofReal_inv, mul_neg,
          Complex.ofReal_neg, neg_mul]) (by simpa using hst)
    have h5 (S : Finset (Fin (l + 1))) : ∑ j ∈ S, (-θ (t j) - -θ (s j)) =
        ((-1 : ℤˣ) : ℤ) * ∑ j ∈ S, (θ (t j) - θ (s j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    simp only [h5] at h3 h4 h6
    refine ⟨-1, M, hM, h3, h4, fun i y hy => ?_⟩
    convert h6 i y hy using 1
    push_cast
    ring

end IsEdgedPath

end KnotContact
