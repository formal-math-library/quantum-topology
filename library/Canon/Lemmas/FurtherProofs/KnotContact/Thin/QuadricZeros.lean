/-
The zeros of the coordinates of discs of the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SinePasses
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Turns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Zeros of the coordinates

Along a disc of the quadric `u v = 1 - Z ^ 2`.  The zeros of the four factors `u`, `v`, `1 - Z` and
`1 + Z` are counted by the changes of their arguments along the boundary.  Where `Z` is nearly `1`
or `-1` the path of which it is the sine passes on one side, and the argument of `u / v` is known.
So these numbers are read off from the ends of the arcs.

## Main definition

* `KnotContact.HasTurn f d`: the change of the argument of a function on the real line.

## Main result

* `KnotContact.IsSineLift.exists_zeros`: the numbers of zeros.
-/

open Set Filter Topology Real

noncomputable section

namespace KnotContact

/-- Along the real line the argument of `f` changes by `d` in all. -/
def HasTurn (f : ℝ → ℂ) (d : ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ s, HasArg (f s) (ψ s)) ∧
    ∃ x, Tendsto ψ atBot (𝓝 x) ∧ Tendsto ψ atTop (𝓝 (x + d))

namespace HasTurn

variable {f g : ℝ → ℂ} {d e : ℝ}

theorem mul (h : HasTurn f d) (h' : HasTurn g e) : HasTurn (fun s => f s * g s) (d + e) := by
  obtain ⟨ψ, hψ, hf, x, hx, hy⟩ := h
  obtain ⟨χ, hχ, hg, x', hx', hy'⟩ := h'
  refine ⟨fun s => ψ s + χ s, hψ.add hχ, fun s => (hf s).mul (hg s), x + x', hx.add hx', ?_⟩
  rw [add_add_add_comm]
  exact hy.add hy'

/-- The change is unique. -/
theorem eq (h : HasTurn f d) (h' : HasTurn f e) : d = e := by
  obtain ⟨ψ, hψ, hf, x, hx, hy⟩ := h
  obtain ⟨χ, hχ, hg, x', hx', hy'⟩ := h'
  have h1 : ∀ s, ψ s + (χ 0 - ψ 0) = χ s := fun s => by
    have h1 := HasArg.sub_eq_sub isPreconnected_univ hψ.continuousOn hχ.continuousOn
      (fun s _ => hf s) (fun s _ => hg s) (mem_univ 0) (mem_univ s)
    linarith
  have h2 := tendsto_nhds_unique hx' ((hx.add_const _).congr h1)
  have h3 := tendsto_nhds_unique hy' ((hy.add_const _).congr h1)
  linarith

end HasTurn

theorem tendsto_ofReal_cocompact {F : Filter ℝ} (h : Tendsto (fun s : ℝ => |s|) F atTop) :
    Tendsto (fun s : ℝ => (s : ℂ)) F (cocompact ℂ ⊓ 𝓟 upperHalf) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (.of_forall fun x => by simp [upperHalf])⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simpa using h

/-- A function near one ray makes no turn. -/
theorem hasTurn_zero {f : ℝ → ℂ} {l : ℂ} (hf : Continuous f) (h : ∀ s, f s ∈ Complex.slitPlane)
    (hl : l ∈ Complex.slitPlane) (hbot : Tendsto f atBot (𝓝 l)) (htop : Tendsto f atTop (𝓝 l)) :
    HasTurn f 0 :=
  ⟨fun s => Complex.arg (f s), continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg (h s)).comp hf.continuousAt,
    fun s => .arg (Complex.slitPlane_ne_zero (h s)), Complex.arg l,
    (Complex.continuousAt_arg hl).tendsto.comp hbot, by
      rw [add_zero]
      exact (Complex.continuousAt_arg hl).tendsto.comp htop⟩

/-- The number of zeros of a function on the half plane. -/
theorem exists_nat_hasTurn {f : ℂ → ℂ} {l : ℂ} (hf : ContinuousOn f upperHalf)
    (hd : DifferentiableOn ℂ f {z | 0 < z.im}) (hl : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l))
    (hl0 : l ≠ 0) (h0 : ∀ s : ℝ, f s ≠ 0) :
    ∃ N : ℕ, HasTurn (fun s => f s) (2 * π * N) ∧ (N = 0 → ∀ z ∈ upperHalf, f z ≠ 0) := by
  have hfc : Continuous fun s : ℝ => f s :=
    hf.comp_continuous Complex.continuous_ofReal fun s => by simp [upperHalf]
  obtain ⟨ψ, hψ, hψf⟩ := exists_hasArg hfc h0
  obtain ⟨x, hx⟩ := HasArg.exists_tendsto hfc hψ hψf hl0
    (hl.comp (tendsto_ofReal_cocompact tendsto_abs_atBot_atTop)) fun T hT => by
      obtain ⟨r, hr⟩ := mem_atBot_sets.1 hT
      exact ⟨Iic r, Iic_mem_atBot r, hr, isPreconnected_Iic⟩
  obtain ⟨y, hy⟩ := HasArg.exists_tendsto hfc hψ hψf hl0
    (hl.comp (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop)) fun T hT => by
      obtain ⟨r, hr⟩ := mem_atTop_sets.1 hT
      exact ⟨Ici r, Ici_mem_atTop r, hr, isPreconnected_Ici⟩
  obtain ⟨N, hN, hN0⟩ := exists_nat_argument_change hf hd hl hl0 h0 hψ
    (fun s => (hψf s).norm_eq) hx hy
  refine ⟨N, ⟨ψ, hψ, hψf, x, hx, by rwa [← hN, add_sub_cancel]⟩, fun h1 z hz => ?_⟩
  rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h2 | h2
  · rw [← show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simpa using h2)]
    exact h0 z.re
  · exact hN0 h1 z h2

/-- A path below the points where its sine is one does not meet an interval. -/
theorem sin_ne_ofReal {x : ℂ} {c r : ℝ} (hc : 0 < c)
    (hx : c ≤ |sin x.re| → x.im * sin x.re < 0) (hr : r ∈ Icc c 1) : Complex.sin x ≠ r := by
  intro h
  have h1 : Complex.sin x =
      (sin x.re * cosh x.im : ℝ) + (cos x.re * sinh x.im : ℝ) * Complex.I := by
    push_cast
    exact Complex.sin_eq x
  rw [h1] at h
  have h2 : sin x.re * cosh x.im = r := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero] using congrArg Complex.re h
  have h3 : cos x.re * sinh x.im = 0 := by
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add] using congrArg Complex.im h
  have h7 : x.im = 0 := by
    refine sinh_eq_zero.1 ((mul_eq_zero.1 h3).elim (fun h4 => ?_) id)
    have h5 : 0 < sin x.re := pos_of_mul_pos_left (h2 ▸ hc.trans_le hr.1) (cosh_pos x.im).le
    have h6 : sin x.re = 1 := by nlinarith [sin_sq_add_cos_sq x.re]
    rw [h6, one_mul] at h2
    nlinarith [cosh_sq x.im, hr.2, cosh_pos x.im]
  rw [h7, cosh_zero, mul_one] at h2
  have h8 := hx (by rw [h2]; exact hr.1.trans (le_abs_self r))
  rw [h7, zero_mul] at h8
  exact h8.false

theorem sub_one_div_sub_mem_slitPlane {w : ℂ} {c : ℝ} (hc : c ≤ 1) (h : ∀ r ∈ Icc c 1, w ≠ r) :
    (w - 1) / (w - c) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h1
  have h2 : w - c ≠ 0 := sub_ne_zero.2 (h c ⟨le_rfl, hc⟩)
  set q := (w - 1) / (w - c) with hq
  have h3 : q = (q.re : ℝ) := Complex.ext rfl (by simpa using h1.2)
  have h4 : 0 < 1 - q.re := by linarith [h1.1]
  have h5 : w - 1 = q.re * (w - c) := by rw [← h3, hq, div_mul_cancel₀ _ h2]
  refine h ((1 - q.re * c) / (1 - q.re)) ⟨?_, ?_⟩ ?_
  · rw [le_div_iff₀ h4]
    linarith
  · rw [div_le_one h4]
    nlinarith [h1.1]
  · rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast h4.ne')]
    push_cast
    linear_combination h5

variable {Z : ℂ → ℂ} {k : ℕ} {t : Fin k → ℝ} {θ : ℝ → ℂ} {a b : Fin (k + 1) → ℂ} {α : ℝ}

/-- The path passes below the points where its sine is one: how often the function takes this
value. -/
theorem IsSineLift.exists_nat_one (h : IsSineLift Z t θ a b) (hα : α ∈ Ioc 0 (π / 2))
    (hc : ∀ s, (∀ i, s ≠ t i) → sin α ≤ |sin (θ s).re| → (θ s).im * sin (θ s).re < 0)
    (ha : ∀ i, |sin (a i).re| ≠ sin α ∧ (sin α ≤ |sin (a i).re| → (a i).im * sin (a i).re < 0))
    (hb : ∀ i, |sin (b i).re| ≠ sin α) :
    ∃ N : ℕ, ∑ i, (⌊((b i).re - α) / (2 * π)⌋ - ⌊((a i).re - α) / (2 * π)⌋) = N ∧
      HasTurn (fun s => Z s - 1) (2 * π * N) ∧ (N = 0 → ∀ z ∈ upperHalf, Z z ≠ 1) := by
  have hpos : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 (by linarith [pi_pos, hα.2])
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ upperHalf := fun s => by simp [upperHalf]
  have hZc : Continuous fun s : ℝ => Z s :=
    h.continuousOn.comp_continuous Complex.continuous_ofReal hreal
  -- the lines over the angle
  have h1 : ∀ {x : ℝ} {m : ℤ}, x = α + 2 * π * m ∨ x = π - α + 2 * π * m → sin x = sin α := by
    rintro x m (rfl | rfl)
    · rw [mul_comm (2 * π), sin_add_int_mul_two_pi]
    · rw [mul_comm (2 * π), sin_add_int_mul_two_pi, sin_pi_sub]
  have h2 : ∀ {x : ℂ}, |sin x.re| ≠ sin α → ∀ m : ℤ, x.re ≠ (α : ℂ).re + 2 * π * m ∧
      (x.re = π - (α : ℂ).re + 2 * π * m → x.im < -(α : ℂ).im) := fun {x} hx m => by
    rw [Complex.ofReal_re]
    exact ⟨fun h => hx (by rw [h1 (.inl h), abs_of_pos hpos]),
      fun h => absurd (by rw [h1 (.inr h), abs_of_pos hpos]) hx⟩
  have h3 : ∀ s, (∀ i, s ≠ t i) → ∀ m : ℤ, (θ s).re = α + 2 * π * m ∨
      (θ s).re = π - α + 2 * π * m → (θ s).im < 0 := fun s hs m hm => by
    have h4 := hc s hs (by rw [h1 hm]; exact le_abs_self _)
    rw [h1 hm] at h4
    exact neg_of_mul_neg_left h4 hpos.le
  have hp : ∀ i, ∀ s ∈ cutArc t i, ∀ m : ℤ, (θ s).re = (α : ℂ).re + 2 * π * m →
      if (fun _ => true : Fin (k + 1) → Bool) i then (θ s).im < (α : ℂ).im
        else (α : ℂ).im < (θ s).im := fun i s hs m hm =>
    h3 s (ne_of_mem_cutArc hs) m (.inl hm)
  have hm : ∀ s, (∀ i, s ≠ t i) → ∀ m : ℤ, (θ s).re = π - (α : ℂ).re + 2 * π * m →
      (θ s).im < -(α : ℂ).im := fun s hs m hm => by
    rw [Complex.ofReal_im, neg_zero]
    exact h3 s hs m (.inr hm)
  have h4 := h.sub_sin_ne_zero (fun _ => true) hp hm fun i => h2 (ha i).1
  obtain ⟨ψ, hψ, hψZ⟩ := exists_hasArg (hZc.sub continuous_const) h4
  obtain ⟨x, y, hx, hy, hxy⟩ := h.exists_argument_change (fun _ => true) hp hm
    (fun i => h2 (ha i).1) (fun i => h2 (hb i)) hψ hψZ
  -- the quotient with the value one
  have h5 : ∀ s : ℝ, ∀ r ∈ Icc (sin α) 1, Z s ≠ r := fun s r hr => by
    by_cases hs : ∀ j, s ≠ t j
    · rw [← h.sin_eq s hs]
      exact sin_ne_ofReal hpos (hc s hs) hr
    · push Not at hs
      obtain ⟨j, rfl⟩ := hs
      rw [← (h.sin_eq_sin j).2]
      exact sin_ne_ofReal hpos (ha _).2 hr
  have h6 : ∀ r ∈ Icc (sin α) 1, Complex.sin (a 0) ≠ r := fun r hr => sin_ne_ofReal hpos (ha 0).2 hr
  have h7 : ∀ {w : ℂ}, (∀ r ∈ Icc (sin α) 1, w ≠ r) → w - sin α ≠ 0 ∧ w - 1 ≠ 0 := fun {w} hw =>
    ⟨sub_ne_zero.2 (hw _ ⟨le_rfl, sin_le_one α⟩),
      sub_ne_zero.2 (by simpa using hw 1 ⟨sin_le_one α, le_rfl⟩)⟩
  have hlim : ∀ {F : Filter ℝ}, Tendsto (fun s : ℝ => |s|) F atTop →
      Tendsto (fun s : ℝ => (Z s - 1) / (Z s - sin α)) F
        (𝓝 ((Complex.sin (a 0) - 1) / (Complex.sin (a 0) - sin α))) := fun hF => by
    have h8 := h.tendsto.comp (tendsto_ofReal_cocompact hF)
    exact (h8.sub_const 1).div (h8.sub_const _) (h7 h6).1
  have h8 := hasTurn_zero (f := fun s => (Z s - 1) / (Z s - sin α))
    ((hZc.sub continuous_const).div (hZc.sub continuous_const) fun s => (h7 (h5 s)).1)
    (fun s => sub_one_div_sub_mem_slitPlane (sin_le_one α) (h5 s))
    (sub_one_div_sub_mem_slitPlane (sin_le_one α) h6) (hlim tendsto_abs_atBot_atTop)
    (hlim tendsto_abs_atTop_atTop)
  have h9 : HasTurn (fun s => Z s - Complex.sin α) (y - x) :=
    ⟨ψ, hψ, hψZ, x, hx, by rwa [add_sub_cancel]⟩
  have h10 := h9.mul h8
  simp only [← Complex.ofReal_sin, mul_div_cancel₀ _ (h7 (h5 _)).1, add_zero] at h10
  obtain ⟨N, hN, hN0⟩ := exists_nat_hasTurn (f := fun z => Z z - 1)
    (h.continuousOn.sub continuousOn_const) (h.differentiableOn.sub_const 1) (h.tendsto.sub_const 1)
    (h7 h6).2 fun s => (h7 (h5 s)).2
  refine ⟨N, ?_, hN, fun h11 z hz => sub_ne_zero.1 (hN0 h11 z hz)⟩
  have h11 := h10.eq hN
  rw [hxy, mul_right_inj' (by positivity)] at h11
  exact_mod_cast h11

variable {u v : ℂ → ℂ} {m : ℕ} {Ψ : ℝ → ℝ} {A B : Fin (k + 1) → ℝ}

/-- The turns along the arcs add up to half the turn of the quotient. -/
theorem IsTurnLift.hasTurn (h : IsTurnLift u v m t Ψ A B) :
    HasTurn (fun s => u s / v s) (2 * ∑ i, (B i - A i)) := by
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ upperHalf := fun s => by simp [upperHalf]
  obtain ⟨ψ, hψ, hψg⟩ := exists_hasArg (f := fun s : ℝ => u s / v s)
    ((h.continuousOn.1.comp_continuous Complex.continuous_ofReal hreal).div
      (h.continuousOn.2.comp_continuous Complex.continuous_ofReal hreal) fun s => (h.ne_zero s).2)
    fun s => div_ne_zero (h.ne_zero s).1 (h.ne_zero s).2
  obtain ⟨n, -, hx, hy, hsum⟩ := exists_argument_arcs h.strictMono hψ hψg
    (G := fun _ s => 2 * Ψ s) (fun i s hs => ((h.continuousAt s
      (ne_of_mem_cutArc hs)).const_mul 2).continuousWithinAt)
    (fun i s hs => by
      refine ⟨‖u s‖ / ‖v s‖, div_pos (norm_pos_iff.2 (h.ne_zero s).1)
        (norm_pos_iff.2 (h.ne_zero s).2), ?_⟩
      rw [div_eq_iff (h.ne_zero s).2, Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact (h.eq s (ne_of_mem_cutArc hs)).trans (mul_right_comm _ _ _))
    (fun i => (h.tendsto_arcStart i).const_mul 2) fun i => (h.tendsto_arcEnd i).const_mul 2
  refine ⟨ψ, hψ, hψg, _, hx 0, ?_⟩
  have h1 := hsum (Fin.last k)
  rw [← Fin.top_eq_last, Finset.Iic_top] at h1
  simp only [← mul_sub, ← Finset.mul_sum] at h1
  rw [h1, Fin.top_eq_last, add_sub_cancel]
  simpa [arcEnd] using hy (Fin.last k)

/-- **The zeros of the coordinates** of a disc of the quadric. -/
theorem IsSineLift.exists_zeros (h : IsSineLift Z t θ a b) (hα : α ∈ Ioc 0 (π / 2))
    (hc : ∀ s, (∀ i, s ≠ t i) → sin α ≤ |sin (θ s).re| → (θ s).im * sin (θ s).re < 0)
    (ha : ∀ i, |sin (a i).re| ≠ sin α ∧ (sin α ≤ |sin (a i).re| → (a i).im * sin (a i).re < 0))
    (hb : ∀ i, |sin (b i).re| ≠ sin α) (h' : IsTurnLift u v m t Ψ A B)
    (huv : ∀ z ∈ upperHalf, u z * v z = 1 - Z z ^ 2) :
    ∃ N N' M M' : ℕ, ∑ i, (⌊((b i).re - α) / (2 * π)⌋ - ⌊((a i).re - α) / (2 * π)⌋) = N ∧
      ∑ i, (⌊((b i).re + α) / (2 * π)⌋ - ⌊((a i).re + α) / (2 * π)⌋) = -N' ∧
      M + M' = N + N' ∧ ∑ i, (B i - A i) = π * (M - M') ∧
      (N = 0 → ∀ z ∈ upperHalf, Z z ≠ 1) ∧ (N' = 0 → ∀ z ∈ upperHalf, Z z ≠ -1) ∧
      (M = 0 → ∀ z ∈ upperHalf, u z ≠ 0) ∧ (M' = 0 → ∀ z ∈ upperHalf, v z ≠ 0) := by
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ upperHalf := fun s => by simp [upperHalf]
  obtain ⟨N, hN, hN1, hN0⟩ := h.exists_nat_one hα hc ha hb
  obtain ⟨N', hN', hN1', hN0'⟩ := h.neg.exists_nat_one hα (by simpa using hc) (by simpa using ha)
    (by simpa using hb)
  obtain ⟨p, q, hp, hpq, hup, hvq⟩ := h'.exists_tendsto
  obtain ⟨M, hM1, hM0⟩ := exists_nat_hasTurn h'.continuousOn.1 h'.differentiableOn.1 hup hp
    fun s => (h'.ne_zero s).1
  obtain ⟨M', hM1', hM0'⟩ := exists_nat_hasTurn h'.continuousOn.2 h'.differentiableOn.2 hvq
    (norm_ne_zero_iff.1 (hpq ▸ norm_ne_zero_iff.2 hp)) fun s => (h'.ne_zero s).2
  have h1 := hN1.mul hN1'
  rw [show (fun s : ℝ => (Z s - 1) * (-Z s - 1)) = fun s : ℝ => u s * v s from
    funext fun s => by rw [huv s (hreal s)]; ring] at h1
  have h2 := hM1'.mul h'.hasTurn
  simp only [mul_div_cancel₀ _ (h'.ne_zero _).2] at h2
  refine ⟨N, N', M, M', hN, ?_, ?_, by linarith [h2.eq hM1], hN0,
    fun h3 z hz h4 => hN0' h3 z hz (by rw [h4, neg_neg]), hM0, hM0'⟩
  · have h3 : ∀ {x : ℂ}, |sin x.re| ≠ sin α →
        ⌊((-x).re - α) / (2 * π)⌋ = -⌊(x.re + α) / (2 * π)⌋ - 1 := fun {x} hx => by
      rw [show ((-x).re - α) / (2 * π) = -((x.re + α) / (2 * π)) by
        rw [Complex.neg_re]; ring, Int.floor_neg, (Int.ceil_eq_floor_add_one_iff_notMem _).2 ?_]
      · ring
      · rintro ⟨l, hl⟩
        rw [eq_div_iff (by positivity)] at hl
        refine hx ?_
        rw [show x.re = l * (2 * π) - α by linarith, sin_int_mul_two_pi_sub, abs_neg,
          abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hα.1.le (by linarith [hα.2, pi_pos]))]
    rw [← hN', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3 (ha i).1, h3 (hb i)]
    ring
  · have h3 := (hM1.mul hM1').eq h1
    rw [← mul_add, ← mul_add, mul_right_inj' (by positivity)] at h3
    exact_mod_cast h3

end KnotContact
