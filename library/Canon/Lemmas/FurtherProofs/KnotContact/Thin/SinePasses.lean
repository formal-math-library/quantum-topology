/-
The values of a sine along the boundary of a half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Barrier
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutLine
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SineLift

/-!
# Passes of a sine

Let the function `Z` on the half plane be the sine of a path `θ` along the boundary, cut at some
points.  The zeros of `Z - sin p` are counted by the change of its argument along the boundary, and
this is read off from the arcs on which `θ` passes the vertical lines over `p` below the height
of `p`.

## Main results

* `KnotContact.IsSineLift.exists_argument_change`: the change of the argument.
* `KnotContact.IsSineLift.exists_sum_floor`, `KnotContact.IsSineLift.exists_sum_floor_above`: how
  often `Z` takes the value `sin p`.
-/

open Set Filter Topology Real

noncomputable section

namespace KnotContact

variable {Z : ℂ → ℂ} {k : ℕ} {t : Fin k → ℝ} {θ : ℝ → ℂ} {a b : Fin (k + 1) → ℂ}

theorem IsSineLift.tendsto_arcStart (h : IsSineLift Z t θ a b) (i : Fin (k + 1)) :
    Tendsto θ (arcStart t i) (𝓝 (a i)) :=
  Fin.cases h.tendsto_atBot h.tendsto_right i

theorem IsSineLift.tendsto_arcEnd (h : IsSineLift Z t θ a b) (i : Fin (k + 1)) :
    Tendsto θ (arcEnd t i) (𝓝 (b i)) := by
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simpa [arcEnd] using h.tendsto_atTop
  · simpa [arcEnd] using h.tendsto_left l

/-- The change of an argument along the real line is the sum of those along the arcs. -/
theorem IsSineLift.exists_sum_argument (h : IsSineLift Z t θ a b) {f : ℝ → ℂ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hf : ∀ s, HasArg (f s) (ψ s)) {V : Fin (k + 1) → ℂ → ℝ}
    (hV : ∀ i, ∀ s ∈ cutArc t i, ContinuousAt (V i) (θ s))
    (hVf : ∀ i, ∀ s ∈ cutArc t i, HasArg (f s) (V i (θ s)))
    (ha : ∀ i, ContinuousAt (V i) (a i)) (hb : ∀ i, ContinuousAt (V i) (b i)) :
    ∃ x y, Tendsto ψ atBot (𝓝 x) ∧ Tendsto ψ atTop (𝓝 y) ∧
      y - x = ∑ i, (V i (b i) - V i (a i)) := by
  obtain ⟨n, -, hx, hy, hxy⟩ := exists_argument_arcs h.strictMono hψ hf
    (G := fun i s => V i (θ s)) (fun i s hs => (ContinuousAt.comp (hV i s hs)
      (h.continuousAt s (ne_of_mem_cutArc hs))).continuousWithinAt) hVf
    (fun i => (ha i).tendsto.comp (h.tendsto_arcStart i))
    fun i => (hb i).tendsto.comp (h.tendsto_arcEnd i)
  refine ⟨_, _, hx 0, by simpa [arcEnd] using hy (Fin.last k), ?_⟩
  rw [← hxy, ← Fin.top_eq_last, Finset.Iic_top]

/-- An argument of `sin (q / 2)`, continuous off the vertical rays downwards from its zeros. -/
def sineArg (q : ℂ) : ℝ :=
  Complex.arg (1 - Complex.exp (q * Complex.I)) - q.re / 2 + π / 2

theorem one_sub_exp_mem_slitPlane {q : ℂ} (h : ∀ m : ℤ, q.re = 2 * π * m → 0 < q.im) :
    1 - Complex.exp (q * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h1
  have h2 : (Complex.exp (q * Complex.I)).re = Real.exp (-q.im) * Real.cos q.re := by
    simp [Complex.exp_re]
  have h3 : (Complex.exp (q * Complex.I)).im = Real.exp (-q.im) * Real.sin q.re := by
    simp [Complex.exp_im]
  rw [Complex.sub_re, Complex.sub_im, h2, h3, Complex.one_re, Complex.one_im, zero_sub, neg_eq_zero,
    mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at h1
  have h4 : 0 < Real.cos q.re := by
    by_contra! h4
    nlinarith [Real.exp_pos (-q.im), h1.1]
  have h5 : Real.cos q.re = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq q.re, h1.2]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h5
  have h6 := h n (by rw [← hn]; ring)
  have h7 : Real.exp (-q.im) < 1 := by simpa using h6
  rw [h5, mul_one] at h1
  linarith [h1.1]

theorem continuousAt_sineArg {q : ℂ} (h : ∀ m : ℤ, q.re = 2 * π * m → 0 < q.im) :
    ContinuousAt sineArg q := by
  have h1 : ContinuousAt (fun q : ℂ => Complex.arg (1 - Complex.exp (q * Complex.I))) q :=
    ContinuousAt.comp (f := fun q : ℂ => 1 - Complex.exp (q * Complex.I))
      (Complex.continuousAt_arg (one_sub_exp_mem_slitPlane h)) (by fun_prop)
  exact (h1.sub (Complex.continuous_re.continuousAt.div_const 2)).add continuousAt_const

theorem hasArg_sineArg {q : ℂ} (h : ∀ m : ℤ, q.re = 2 * π * m → 0 < q.im) :
    HasArg (Complex.sin (q / 2)) (sineArg q) := by
  have h0 := Complex.slitPlane_ne_zero (one_sub_exp_mem_slitPlane h)
  refine ⟨Real.exp (q.im / 2) * ‖1 - Complex.exp (q * Complex.I)‖ / 2, by positivity, ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I (1 - Complex.exp (q * Complex.I))
  have h2 : Complex.exp (sineArg q * Complex.I) =
      Complex.exp (Complex.arg (1 - Complex.exp (q * Complex.I)) * Complex.I) *
        Complex.exp (-(q.re / 2) * Complex.I) * Complex.I := by
    refine Eq.trans ?_ (congrArg _ Complex.exp_pi_div_two_mul_I)
    rw [← Complex.exp_add, ← Complex.exp_add, sineArg]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (-(q / 2) * Complex.I) =
      Real.exp (q.im / 2) * Complex.exp (-(q.re / 2) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im q]
    push_cast
    linear_combination (-(q.im : ℂ) / 2) * Complex.I_sq
  have h4 : Complex.exp (q / 2 * Complex.I) =
      Complex.exp (-(q / 2) * Complex.I) * Complex.exp (q * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h2, Complex.sin, h4, h3]
  push_cast
  linear_combination (-Complex.exp (q.im / 2) * Complex.exp (-(q.re / 2) * Complex.I) *
    Complex.I / 2) * h1

theorem sineArg_add (q : ℂ) (m : ℤ) : sineArg (q + 2 * π * m) = sineArg q - π * m := by
  have h1 : (q + 2 * π * m) * Complex.I = q * Complex.I + m * (2 * π * Complex.I) := by ring
  have h2 : (q + 2 * π * m : ℂ).re = q.re + 2 * π * m := by
    rw [Complex.add_re]
    congr 1
    exact_mod_cast Complex.ofReal_re (2 * π * m)
  rw [sineArg, sineArg, h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, h2]
  ring

theorem sineArg_neg {q : ℂ} (hq : ∀ m : ℤ, q.re ≠ 2 * π * m) :
    sineArg (-q) - π = sineArg q + 2 * π * ⌊q.re / (2 * π)⌋ := by
  have hπ : 0 < 2 * π := by positivity
  have key : ∀ {q : ℂ}, q.re ∈ Ioo 0 (2 * π) → sineArg (-q) - π = sineArg q := fun {q} hq => by
    have hm : ∀ q : ℂ, q.re ∈ Ioo 0 (2 * π) → ∀ m : ℤ, q.re ≠ 2 * π * m := fun q hq m hm => by
      rw [hm, mem_Ioo, mul_pos_iff_of_pos_left hπ, mul_lt_iff_lt_one_right hπ] at hq
      have h1 : 0 < m := by exact_mod_cast hq.1
      have h2 : m < 1 := by exact_mod_cast hq.2
      omega
    have hm' : ∀ q : ℂ, q.re ∈ Ioo 0 (2 * π) → ∀ m : ℤ, (-q).re ≠ 2 * π * m := fun q hq m h1 =>
      hm q hq (-m) (by rw [Int.cast_neg, mul_neg, ← h1, Complex.neg_re, neg_neg])
    have h1 := HasArg.sub_eq_sub (S := {q : ℂ | q.re ∈ Ioo 0 (2 * π)})
      (f := fun q => Complex.sin (q / 2)) (φ := sineArg) (ψ := fun q => sineArg (-q) - π)
      ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected
      (fun q hq => (continuousAt_sineArg fun m h => absurd h (hm q hq m)).continuousWithinAt)
      (fun q hq => ((ContinuousAt.comp (f := fun q : ℂ => -q) (continuousAt_sineArg fun m h =>
        absurd h (hm' q hq m)) continuousAt_neg).sub continuousAt_const).continuousWithinAt)
      (fun q hq => hasArg_sineArg fun m h => absurd h (hm q hq m))
      (fun q hq => by
        simpa [neg_div] using (hasArg_sineArg fun m h => absurd h (hm' q hq m)).sub_pi)
      (x := π) (y := q) (by simp [pi_pos]) hq
    have h2 : sineArg π = 0 := by
      rw [sineArg, Complex.exp_pi_mul_I]
      norm_num
    have h3 : sineArg (-π) = π := by
      rw [sineArg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
      ring
    linarith
  set m := ⌊q.re / (2 * π)⌋
  obtain ⟨q', hq'⟩ : ∃ q', q = q' + 2 * π * m := ⟨q - 2 * π * m, by ring⟩
  have h1 : q.re = q'.re + 2 * π * m := by
    rw [hq', Complex.add_re]
    congr 1
    exact_mod_cast Complex.ofReal_re (2 * π * m)
  have h2 : q'.re ∈ Ioo 0 (2 * π) := by
    have h3 := Int.floor_le (q.re / (2 * π))
    have h4 := Int.lt_floor_add_one (q.re / (2 * π))
    rw [le_div_iff₀ hπ] at h3
    rw [div_lt_iff₀ hπ] at h4
    refine ⟨lt_of_le_of_ne (by linarith) fun h5 => hq m (by rw [h1, ← h5, zero_add]), by linarith⟩
  have h3 : -q = -q' + 2 * π * (-m : ℤ) := by
    rw [hq']
    push_cast
    ring
  rw [h3, sineArg_add, hq', sineArg_add, ← key h2]
  push_cast
  ring

/-- The sum of the two arguments depends on the sine only. -/
theorem sineArg_add_sineArg_eq {x y p : ℂ} (h : Complex.sin x = Complex.sin y) :
    sineArg (x - p) + sineArg (π - x - p) = sineArg (y - p) + sineArg (π - y - p) := by
  obtain ⟨m, rfl | rfl⟩ := Complex.sin_eq_sin_iff.1 h
  · rw [show 2 * m * π + x - p = x - p + 2 * π * m by ring, sineArg_add,
      show π - (2 * m * π + x) - p = π - x - p + 2 * π * (-m : ℤ) by push_cast; ring, sineArg_add]
    push_cast
    ring
  · rw [show (2 * m + 1) * π - x - p = π - x - p + 2 * π * m by ring, sineArg_add,
      show π - ((2 * m + 1) * π - x) - p = x - p + 2 * π * (-m : ℤ) by push_cast; ring, sineArg_add]
    push_cast
    ring

/-- The numbers with a given sine. -/
theorem exists_re_eq_of_sin_eq {x p : ℂ} (hx : Complex.sin x = Complex.sin p) :
    ∃ m : ℤ, (x.re = p.re + 2 * π * m ∧ x.im = p.im) ∨
      (x.re = π - p.re + 2 * π * m ∧ x.im = -p.im) := by
  have hre : ∀ m : ℤ, (2 * m * π : ℂ) = ((2 * π * m : ℝ) : ℂ) := fun m => by push_cast; ring
  obtain ⟨m, h1 | h1⟩ := Complex.sin_eq_sin_iff.1 hx.symm
  · refine ⟨m, .inl ?_⟩
    rw [h1, hre]
    simp [add_comm]
  · refine ⟨m, .inr ?_⟩
    rw [h1, add_mul, one_mul, hre]
    simp
    ring

namespace IsSineLift

/-- At the cut points and at infinity the ends of the arcs fit together. -/
theorem sin_eq_sin (h : IsSineLift Z t θ a b) (j : Fin k) :
    Complex.sin (b j.castSucc) = Z (t j) ∧ Complex.sin (a j.succ) = Z (t j) := by
  have h1 : ContinuousAt (fun s : ℝ => Z s) (t j) :=
    (h.continuousOn.comp_continuous Complex.continuous_ofReal fun s => by
      simp [upperHalf]).continuousAt
  have h2 : ∀ {F : Filter ℝ} {x : ℂ} {i : Fin (k + 1)} [F.NeBot], F ≤ 𝓝 (t j) →
      cutArc t i ∈ F → Tendsto θ F (𝓝 x) → Complex.sin x = Z (t j) := fun hF hi hx =>
    tendsto_nhds_unique ((Complex.continuous_sin.continuousAt.tendsto.comp hx).congr'
      (mem_of_superset hi fun s hs => h.sin_eq s (ne_of_mem_cutArc hs))) (h1.tendsto.mono_left hF)
  have := arcEnd_neBot (t := t) j.castSucc
  have := arcStart_neBot (t := t) j.succ
  exact ⟨h2 (F := arcEnd t j.castSucc) (by simpa [arcEnd] using nhdsWithin_le_nhds)
    (cutArc_mem_arcEnd h.strictMono _) (h.tendsto_arcEnd _),
    h2 (F := arcStart t j.succ) nhdsWithin_le_nhds
      (cutArc_mem_arcStart h.strictMono _) (h.tendsto_arcStart _)⟩

theorem sin_last (h : IsSineLift Z t θ a b) :
    Complex.sin (b (Fin.last k)) = Complex.sin (a 0) := by
  have h1 : Tendsto (fun s : ℝ => (s : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 upperHalf) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (.of_forall fun x => by simp [upperHalf])⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop
  have h2 := cutArc_mem_arcEnd h.strictMono (Fin.last k)
  rw [arcEnd, Fin.snoc_last] at h2
  exact tendsto_nhds_unique ((Complex.continuous_sin.continuousAt.tendsto.comp
    h.tendsto_atTop).congr' (mem_of_superset h2 fun s hs => h.sin_eq s (ne_of_mem_cutArc hs)))
    (h.tendsto.comp h1)

/-- The change of an argument of `Z - sin p` along the boundary. -/
theorem exists_argument_change (h : IsSineLift Z t θ a b) {p : ℂ} (below : Fin (k + 1) → Bool)
    (hp : ∀ i, ∀ s ∈ cutArc t i, ∀ m : ℤ, (θ s).re = p.re + 2 * π * m →
        if below i then (θ s).im < p.im else p.im < (θ s).im)
    (hm : ∀ s, (∀ i, s ≠ t i) → ∀ m : ℤ, (θ s).re = π - p.re + 2 * π * m → (θ s).im < -p.im)
    (ha : ∀ i (m : ℤ), (a i).re ≠ p.re + 2 * π * m ∧
      ((a i).re = π - p.re + 2 * π * m → (a i).im < -p.im))
    (hb : ∀ i (m : ℤ), (b i).re ≠ p.re + 2 * π * m ∧
      ((b i).re = π - p.re + 2 * π * m → (b i).im < -p.im))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψZ : ∀ s : ℝ, HasArg (Z s - Complex.sin p) (ψ s)) :
    ∃ x y, Tendsto ψ atBot (𝓝 x) ∧ Tendsto ψ atTop (𝓝 y) ∧
      y - x = 2 * π * (∑ i, if below i then
        ⌊((b i).re - p.re) / (2 * π)⌋ - ⌊((a i).re - p.re) / (2 * π)⌋ else 0 : ℤ) := by
  -- the two factors
  let W : Bool → ℂ → ℝ := fun c x => if c then sineArg (-(x - p)) - π else sineArg (x - p)
  have hW : ∀ (c : Bool) (x : ℂ), (∀ m : ℤ, x.re = p.re + 2 * π * m →
      if c then x.im < p.im else p.im < x.im) →
        ContinuousAt (W c) x ∧ HasArg (Complex.sin ((x - p) / 2)) (W c x) := by
    intro c x hx
    cases c
    · have h1 : ∀ m : ℤ, (x - p).re = 2 * π * m → 0 < (x - p).im := fun m h2 => by
        have h3 := hx m (by rw [← h2, Complex.sub_re]; ring)
        rw [Complex.sub_im]
        simpa using h3
      exact ⟨ContinuousAt.comp (f := fun x : ℂ => x - p) (continuousAt_sineArg h1) (by fun_prop),
        hasArg_sineArg h1⟩
    · have h1 : ∀ m : ℤ, (-(x - p)).re = 2 * π * m → 0 < (-(x - p)).im := fun m h2 => by
        have h3 := hx (-m) (by
          rw [Int.cast_neg, mul_neg, ← h2, Complex.neg_re, Complex.sub_re]
          ring)
        rw [Complex.neg_im, Complex.sub_im]
        simpa using h3
      refine ⟨(ContinuousAt.comp (f := fun x : ℂ => -(x - p)) (continuousAt_sineArg h1)
        (by fun_prop)).sub continuousAt_const, ?_⟩
      have h2 := (hasArg_sineArg h1).sub_pi
      rwa [neg_div, Complex.sin_neg, neg_neg] at h2
  have hW' : ∀ x : ℂ, (∀ m : ℤ, x.re = π - p.re + 2 * π * m → x.im < -p.im) →
      ContinuousAt (fun x => sineArg (π - x - p)) x ∧
        HasArg (Complex.cos ((x + p) / 2)) (sineArg (π - x - p)) := by
    intro x hx
    have h1 : ∀ m : ℤ, (π - x - p).re = 2 * π * m → 0 < (π - x - p).im := fun m h2 => by
      have h3 := hx (-m) (by
        rw [Int.cast_neg, mul_neg, ← h2, Complex.sub_re, Complex.sub_re, Complex.ofReal_re]
        ring)
      rw [Complex.sub_im, Complex.sub_im, Complex.ofReal_im]
      linarith
    refine ⟨ContinuousAt.comp (f := fun x : ℂ => π - x - p) (continuousAt_sineArg h1)
      (by fun_prop), ?_⟩
    have h2 := hasArg_sineArg h1
    rwa [show (π - x - p) / 2 = π / 2 - (x + p) / 2 by ring, Complex.sin_pi_div_two_sub] at h2
  -- the change along the arcs
  obtain ⟨x, y, hx, hy, hxy⟩ := h.exists_sum_argument hψ hψZ
    (V := fun i x => W (below i) x + sineArg (π - x - p))
    (fun i s hs => (hW _ _ (hp i s hs)).1.add (hW' _ (hm s (ne_of_mem_cutArc hs))).1)
    (fun i s hs => by
      rw [← h.sin_eq s (ne_of_mem_cutArc hs), Complex.sin_sub_sin, mul_assoc]
      exact ((hW _ _ (hp i s hs)).2.mul (hW' _ (hm s (ne_of_mem_cutArc hs))).2).two_mul)
    (fun i => (hW _ _ fun m h1 => absurd h1 (ha i m).1).1.add
      (hW' _ fun m => (ha i m).2).1)
    (fun i => (hW _ _ fun m h1 => absurd h1 (hb i m).1).1.add
      (hW' _ fun m => (hb i m).2).1)
  refine ⟨x, y, hx, hy, ?_⟩
  have h1 : ∀ (c : Bool) (x : ℂ), (∀ m : ℤ, x.re ≠ p.re + 2 * π * m) →
      W c x = sineArg (x - p) + 2 * π * (if c then ⌊(x.re - p.re) / (2 * π)⌋ else 0 : ℤ) := by
    intro c x hx
    cases c
    · simp [W]
    · have h2 := sineArg_neg (q := x - p) fun m h3 => hx m (by rw [← h3, Complex.sub_re]; ring)
      simpa [W] using h2
  have h2 : ∑ i, (sineArg (b i - p) + sineArg (π - b i - p) -
      (sineArg (a i - p) + sineArg (π - a i - p))) = 0 := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (fun i => sineArg (a i - p) + _), sineArg_add_sineArg_eq h.sin_last,
      sub_eq_zero, add_comm]
    exact congrArg _ (Finset.sum_congr rfl fun j _ =>
      sineArg_add_sineArg_eq ((h.sin_eq_sin j).1.trans (h.sin_eq_sin j).2.symm))
  rw [hxy, ← sub_zero (∑ i, _), ← h2, ← Finset.sum_sub_distrib, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 _ _ fun m => (ha i m).1, h1 _ _ fun m => (hb i m).1]
  split_ifs
  · push_cast
    ring
  · push_cast
    ring

/-- On the boundary the function does not take the value `sin p`. -/
theorem sub_sin_ne_zero (h : IsSineLift Z t θ a b) {p : ℂ} (below : Fin (k + 1) → Bool)
    (hp : ∀ i, ∀ s ∈ cutArc t i, ∀ m : ℤ, (θ s).re = p.re + 2 * π * m →
        if below i then (θ s).im < p.im else p.im < (θ s).im)
    (hm : ∀ s, (∀ i, s ≠ t i) → ∀ m : ℤ, (θ s).re = π - p.re + 2 * π * m → (θ s).im < -p.im)
    (ha : ∀ i (m : ℤ), (a i).re ≠ p.re + 2 * π * m ∧
      ((a i).re = π - p.re + 2 * π * m → (a i).im < -p.im)) (s : ℝ) :
    Z s - Complex.sin p ≠ 0 := by
  rw [sub_ne_zero]
  intro hs
  by_cases h1 : ∀ j, s ≠ t j
  · obtain ⟨i, hi⟩ := exists_mem_cutArc h.strictMono h1
    rw [← h.sin_eq s h1] at hs
    obtain ⟨m, h2 | h2⟩ := exists_re_eq_of_sin_eq hs
    · have h3 := hp i s hi m h2.1
      split_ifs at h3
      exacts [h3.ne h2.2, h3.ne h2.2.symm]
    · exact (hm s h1 m h2.1).ne h2.2
  · push Not at h1
    obtain ⟨j, rfl⟩ := h1
    obtain ⟨m, h2 | h2⟩ := exists_re_eq_of_sin_eq ((h.sin_eq_sin j).2.trans hs)
    exacts [(ha _ m).1 h2.1, ((ha _ m).2 h2.1).ne h2.2]

/-- **Passes below a point.** On each arc the path crosses the vertical lines over `p`, modulo
`2π`, either always below or always above the height of `p`, and it always crosses those over the
mirror image `π - p` below its height.  Then the arcs below `p` say how often `Z` takes the value
`sin p`. -/
theorem exists_sum_floor (h : IsSineLift Z t θ a b) {p : ℂ} (below : Fin (k + 1) → Bool)
    (hp : ∀ (i : Fin (k + 1)) (s : ℝ), (∀ j : Fin k, if j.castSucc < i then t j < s else s < t j) →
      ∀ m : ℤ, (θ s).re = p.re + 2 * π * m →
        if below i then (θ s).im < p.im else p.im < (θ s).im)
    (hm : ∀ s, (∀ i, s ≠ t i) → ∀ m : ℤ, (θ s).re = π - p.re + 2 * π * m → (θ s).im < -p.im)
    (ha : ∀ i (m : ℤ), (a i).re ≠ p.re + 2 * π * m ∧
      ((a i).re = π - p.re + 2 * π * m → (a i).im < -p.im))
    (hb : ∀ i (m : ℤ), (b i).re ≠ p.re + 2 * π * m ∧
      ((b i).re = π - p.re + 2 * π * m → (b i).im < -p.im)) :
    ∃ N : ℕ, (∑ i, if below i then
      ⌊((b i).re - p.re) / (2 * π)⌋ - ⌊((a i).re - p.re) / (2 * π)⌋ else 0) = N ∧
      (N = 0 → ∀ z ∈ upperHalf, Z z ≠ Complex.sin p) := by
  have h0 := h.sub_sin_ne_zero below hp hm ha
  obtain ⟨ψ, hψ, hψZ⟩ := exists_hasArg ((h.continuousOn.comp_continuous Complex.continuous_ofReal
    fun s => by simp [upperHalf]).sub continuous_const) h0
  obtain ⟨x, y, hx, hy, hxy⟩ := h.exists_argument_change below hp hm ha hb hψ hψZ
  obtain ⟨N, hN, hN0⟩ := exists_nat_argument_change (h.continuousOn.sub continuousOn_const)
    (h.differentiableOn.sub_const _) (h.tendsto.sub_const _) (sub_ne_zero.2 fun h1 => by
      obtain ⟨m, h2 | h2⟩ := exists_re_eq_of_sin_eq h1
      exacts [(ha _ m).1 h2.1, ((ha _ m).2 h2.1).ne h2.2]) h0 hψ (fun s => (hψZ s).norm_eq) hx hy
  refine ⟨N, ?_, fun h1 z hz => ?_⟩
  · rw [hxy, mul_right_inj' (by positivity)] at hN
    exact_mod_cast hN
  · rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h2 | h2
    · have h3 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h2)
      rw [← h3]
      exact sub_ne_zero.1 (h0 z.re)
    · exact sub_ne_zero.1 (hN0 h1 z h2)

/-- The negative of the function. -/
theorem neg (h : IsSineLift Z t θ a b) :
    IsSineLift (fun z => -Z z) t (fun s => -θ s) (fun i => -a i) fun i => -b i where
  strictMono := h.strictMono
  continuousOn := h.continuousOn.neg
  differentiableOn := h.differentiableOn.neg
  tendsto := by simpa using h.tendsto.neg
  continuousAt s hs := (h.continuousAt s hs).neg
  sin_eq s hs := by rw [Complex.sin_neg, h.sin_eq s hs]
  tendsto_atBot := h.tendsto_atBot.neg
  tendsto_atTop := h.tendsto_atTop.neg
  tendsto_left i := (h.tendsto_left i).neg
  tendsto_right i := (h.tendsto_right i).neg

/-- The same where the path crosses the lines over the mirror image above its height. -/
theorem exists_sum_floor_above (h : IsSineLift Z t θ a b) {p : ℂ}
    (below : Fin (k + 1) → Bool)
    (hp : ∀ (i : Fin (k + 1)) (s : ℝ), (∀ j : Fin k, if j.castSucc < i then t j < s else s < t j) →
      ∀ m : ℤ, (θ s).re = p.re + 2 * π * m →
        if below i then (θ s).im < p.im else p.im < (θ s).im)
    (hm : ∀ s, (∀ i, s ≠ t i) → ∀ m : ℤ, (θ s).re = π - p.re + 2 * π * m → -p.im < (θ s).im)
    (ha : ∀ i (m : ℤ), (a i).re ≠ p.re + 2 * π * m ∧
      ((a i).re = π - p.re + 2 * π * m → -p.im < (a i).im))
    (hb : ∀ i (m : ℤ), (b i).re ≠ p.re + 2 * π * m ∧
      ((b i).re = π - p.re + 2 * π * m → -p.im < (b i).im)) :
    ∃ N : ℕ, (∑ i, if below i then 0 else
      ⌊((b i).re - p.re) / (2 * π)⌋ - ⌊((a i).re - p.re) / (2 * π)⌋) = -N ∧
      (N = 0 → ∀ z ∈ upperHalf, Z z ≠ Complex.sin p) := by
  have h0 : ∀ {x : ℂ}, (∀ m : ℤ, x.re = π - p.re + 2 * π * m → -p.im < x.im) →
      ∀ m : ℤ, (-x).re = π - (-p).re + 2 * π * m → (-x).im < -(-p).im := fun {x} hx m h1 => by
    have h2 := hx (-m - 1) (by
      rw [Complex.neg_re, Complex.neg_re] at h1
      push_cast
      linarith)
    rw [Complex.neg_im, Complex.neg_im]
    linarith
  have h1 : ∀ {x : ℂ}, (∀ m : ℤ, x.re ≠ p.re + 2 * π * m) →
      ∀ m : ℤ, (-x).re ≠ (-p).re + 2 * π * m := fun {x} hx m h1 => hx (-m) <| by
    rw [Complex.neg_re, Complex.neg_re] at h1
    push_cast
    linarith
  obtain ⟨N, hN, hN0⟩ := h.neg.exists_sum_floor (p := -p) (fun i => !below i)
    (fun i s hs m h2 => by
      have h3 := hp i s hs (-m) (by
        rw [Complex.neg_re, Complex.neg_re] at h2
        push_cast
        linarith)
      cases hi : below i <;> simpa [hi] using h3)
    (fun s hs => h0 (hm s hs))
    (fun i m => ⟨h1 (fun m => (ha i m).1) m, h0 (fun m => (ha i m).2) m⟩)
    fun i m => ⟨h1 (fun m => (hb i m).1) m, h0 (fun m => (hb i m).2) m⟩
  refine ⟨N, ?_, fun h2 z hz h3 => hN0 h2 z hz (by rw [h3, Complex.sin_neg])⟩
  have h2 : ∀ {x : ℂ}, (∀ m : ℤ, x.re ≠ p.re + 2 * π * m) →
      ⌊((-x).re - (-p).re) / (2 * π)⌋ = -⌊(x.re - p.re) / (2 * π)⌋ - 1 := fun {x} hx => by
    rw [show ((-x).re - (-p).re) / (2 * π) = -((x.re - p.re) / (2 * π)) by
      rw [Complex.neg_re, Complex.neg_re]; ring, Int.floor_neg,
      (Int.ceil_eq_floor_add_one_iff_notMem _).2 ?_]
    · ring
    · rintro ⟨m, hm⟩
      rw [eq_div_iff (by positivity)] at hm
      exact hx m (by linarith)
  rw [← hN, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2 fun m => (ha i m).1, h2 fun m => (hb i m).1]
  cases below i
  · simp
    ring
  · simp

end IsSineLift

end KnotContact
