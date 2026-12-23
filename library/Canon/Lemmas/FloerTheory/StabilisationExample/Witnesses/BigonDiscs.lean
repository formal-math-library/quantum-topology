/-
The holomorphic discs of the meridian and the sine wave through a point of the upper bigon.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.SphereTurns
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Models.FloerAnalysis.SineBigonClass

/-!
# Discs through a point of a bigon

On the torus of two angles let `v` be a holomorphic disc from the crossing at the angle `0` of the
meridian and the sine wave to the one at the angle `π`, for the complex structure of the first
symmetric product.  Its lift `g` to the plane starts at `0`, follows the axis and the sine, and
turns about a point `(x, y)` between them as often as the arcs pass over `x`, with the sign of
the bigon.  A holomorphic function takes no value a negative number of times, so the lift ends at
`π` or at `-π`, and takes the lifts of a point of the upper bigon once at most, with multiplicity
one.

## Main results

* `FloerTheory.BigonDiscs.deriv_ne_zero_of_hasWinding_one`: a zero counted once is simple.
* `FloerTheory.BigonDiscs.hasWinding_sub`: the turns about a point of a bigon.
* `FloerTheory.BigonDiscs.isTransverseCrossing_bigon`: a disc crosses the point of a bigon once,
  transversally and positively.
-/

open scoped Manifold ContDiff Real Topology
open Complex Metric Set Filter HeegaardFloer FloerAnalysis
open HeegaardFloer.ModelDisk
open FloerAnalysis.SineBigon (single wave)

noncomputable section

namespace FloerTheory.BigonDiscs

/-! ### Zeros of holomorphic functions on the disc and their turns -/

section Zeros

variable {G : ℂ → ℂ} {n : ℤ}

/-- The zeros of a holomorphic function of the closed disc that turns along the boundary are
finitely many, interior and of finite order, and no more than the turns. -/
theorem exists_finset_zeros (hc : ContinuousOn G (closedBall 0 1))
    (hd : DifferentiableOn ℂ G (ball 0 1)) (hn : HasWinding G n) :
    ∃ Z : Finset ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 ↔ z ∈ Z) ∧ (Z.card : ℤ) ≤ n ∧
      ∀ a ∈ Z, ‖a‖ < 1 ∧ ∃ (k : ℕ) (e : ℂ → ℂ), 0 < k ∧ AnalyticAt ℂ e a ∧ e a ≠ 0 ∧
        ∀ᶠ z in 𝓝 a, G z = (z - a) ^ k * e z := by
  have han : ∀ a ∈ ball (0 : ℂ) 1, AnalyticAt ℂ G a := fun a ha =>
    hd.analyticAt (isOpen_ball.mem_nhds ha)
  have hord : ∀ a ∈ ball (0 : ℂ) 1, ¬ ∀ᶠ z in 𝓝 a, G z = 0 := by
    intro a ha h
    have hz : EqOn G 0 (ball 0 1) :=
      (hd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected ha h
    have h1 : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      simp
    have := hz.of_subset_closure hc continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge (show (1 : ℂ) ∈ closedBall 0 1 by simp)
    exact hn.ne_zero (norm_one (α := ℂ)) this
  have hball : ∀ a ∈ closedBall (0 : ℂ) 1, G a = 0 → a ∈ ball (0 : ℂ) 1 := fun a ha h =>
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 ha).lt_of_ne fun e => hn.ne_zero e h)
  have hfin : {a ∈ closedBall (0 : ℂ) 1 | G a = 0}.Finite := by
    refine ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    rintro a ⟨hac, ha⟩
    rw [inf_principal_eq_bot]
    filter_upwards [(han a (hball a hac ha)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (hord a (hball a hac ha))] with z hz hmem
    exact hz hmem.2
  have hfac : ∀ a ∈ hfin.toFinset, ‖a‖ < 1 ∧ ∃ (k : ℕ) (e : ℂ → ℂ), 0 < k ∧
      AnalyticAt ℂ e a ∧ e a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, G z = (z - a) ^ k * e z := by
    intro a ha
    obtain ⟨hac, ha0⟩ := hfin.mem_toFinset.1 ha
    refine ⟨mem_ball_zero_iff.1 (hball a hac ha0), ?_⟩
    obtain ⟨k, e, he, he0, hpow⟩ := (han a
      (hball a hac ha0)).exists_eventuallyEq_pow_smul_nonzero_iff.2 (hord a (hball a hac ha0))
    refine ⟨k, e, Nat.pos_of_ne_zero fun hk => he0 ?_, he, he0, hpow.mono fun z hz => hz⟩
    simpa [hk, ha0] using hpow.self_of_nhds.symm
  have hiff : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 ↔ z ∈ hfin.toFinset := fun z hz => by
    simp [mem_closedBall_zero_iff.1 hz]
  refine ⟨hfin.toFinset, hiff, card_le_of_hasWinding hc hiff (fun a ha => ?_) hn, hfac⟩
  obtain ⟨ha1, k, e, hk, he, he0, h⟩ := hfac a ha
  exact ⟨ha1, k, e, hk, he.continuousAt, he0, h⟩

/-- A function that turns once has at most one zero, and the zero is simple. -/
theorem deriv_ne_zero_of_hasWinding_one (hc : ContinuousOn G (closedBall 0 1))
    (hd : DifferentiableOn ℂ G (ball 0 1)) (hn : HasWinding G 1) {a : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (h0 : G a = 0) :
    ‖a‖ < 1 ∧ deriv G a ≠ 0 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 → z = a := by
  obtain ⟨Z, hZ, hcard, hfac⟩ := exists_finset_zeros hc hd hn
  have haZ := (hZ a ha).1 h0
  have hone : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 → z = a := fun z hz hz0 =>
    Finset.card_le_one.1 (by exact_mod_cast hcard) z ((hZ z hz).1 hz0) a haZ
  obtain ⟨ha1, k, e, hk, he, he0, heq⟩ := hfac a haZ
  refine ⟨ha1, ?_, hone⟩
  set H : ℂ → ℂ := fun z => if z = a then e a else G z / (z - a) ^ k with hH
  have hHa : H =ᶠ[𝓝 a] e := by
    filter_upwards [heq] with z hz
    by_cases h : z = a
    · simp [hH, h]
    · simp [hH, h, hz, sub_ne_zero.2 h]
  have hHc : ContinuousOn H (closedBall 0 1) := fun z hz => by
    rcases eq_or_ne z a with rfl | hza
    · exact (he.continuousAt.congr hHa.symm).continuousWithinAt
    · have hev : H =ᶠ[𝓝 z] fun w => G w / (w - a) ^ k := by
        filter_upwards [isOpen_ne.mem_nhds hza] with w hw
        simp [hH, hw]
      exact ((hc z hz).div ((by fun_prop : Continuous fun w : ℂ => (w - a) ^ k).continuousWithinAt)
        (pow_ne_zero _ (sub_ne_zero.2 hza))).congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
  have hH0 : ∀ z ∈ closedBall (0 : ℂ) 1, H z ≠ 0 := fun z hz h => by
    rcases eq_or_ne z a with rfl | hza
    · exact he0 (by simpa [hH] using h)
    · rw [show H z = G z / (z - a) ^ k by simp [hH, hza], div_eq_zero_iff] at h
      exact hza (hone z hz (h.resolve_right (pow_ne_zero _ (sub_ne_zero.2 hza))))
  have hpow : ∀ j : ℕ, HasWinding (fun z => (z - a) ^ j) j := by
    intro j
    induction j with
    | zero => simpa using hasWinding_const one_ne_zero
    | succ j ihj => simpa [pow_succ] using ihj.mul (hasWinding_sub_const ha1)
  have hk1 : ((1 : ℤ) : ℤ) = (k : ℤ) + 0 :=
    hn.unique (((hpow k).mul (hasWinding_zero_of_forall_ne_zero hHc hH0)).congr fun z hz => by
      rcases eq_or_ne z a with rfl | hza
      · exact absurd hz ha1.ne
      · simp [hH, hza, mul_div_cancel₀, sub_ne_zero.2 hza])
  obtain rfl : k = 1 := by omega
  have hder : HasDerivAt (fun z => (z - a) ^ 1 * e z) (e a) a := by
    refine (((hasDerivAt_id a).sub_const a).mul he.differentiableAt.hasDerivAt).congr_deriv
      (by simp) |>.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp
  rw [(hder.congr_of_eventuallyEq heq).deriv]
  exact he0

end Zeros

/-! ### Turns about a point between the axis and the sine -/

/-- The argument of a number off the upward ray, in `(-3π/2, π/2)`. -/
def downArg (w : ℂ) : ℝ := (w * I).arg - π / 2

/-- The argument of a number off the downward ray, in `(-π/2, 3π/2)`. -/
def upArg (w : ℂ) : ℝ := (w * -I).arg + π / 2

/-- Along the downward argument the unit complex number is the direction. -/
theorem exp_downArg {w : ℂ} (hw : w ≠ 0) : Complex.exp (downArg w * I) = w / ‖w‖ := by
  rw [downArg, ofReal_sub, sub_mul, Complex.exp_sub, exp_arg_mul_I (mul_ne_zero hw I_ne_zero),
    show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; rfl, Complex.exp_pi_div_two_mul_I, norm_mul,
    norm_I, mul_one]
  field_simp

/-- Along the upward argument the unit complex number is the direction. -/
theorem exp_upArg {w : ℂ} (hw : w ≠ 0) : Complex.exp (upArg w * I) = w / ‖w‖ := by
  rw [upArg, ofReal_add, add_mul, Complex.exp_add,
    exp_arg_mul_I (mul_ne_zero hw (neg_ne_zero.2 I_ne_zero)),
    show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; rfl, Complex.exp_pi_div_two_mul_I, norm_mul,
    norm_neg, norm_I, mul_one]
  ring_nf
  simp

/-- The downward argument is continuous off the upward ray. -/
theorem continuousAt_downArg {w : ℂ} (hw : w.re ≠ 0 ∨ w.im < 0) : ContinuousAt downArg w := by
  refine (ContinuousAt.comp (g := Complex.arg) (continuousAt_arg ?_) (by fun_prop)).sub
    continuousAt_const
  rw [mem_slitPlane_iff]
  rcases hw with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl (by simpa using h)

/-- The upward argument is continuous off the downward ray. -/
theorem continuousAt_upArg {w : ℂ} (hw : w.re ≠ 0 ∨ 0 < w.im) : ContinuousAt upArg w := by
  refine (ContinuousAt.comp (g := Complex.arg) (continuousAt_arg ?_) (by fun_prop)).add
    continuousAt_const
  rw [mem_slitPlane_iff]
  rcases hw with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl (by simpa using h)

/-- The two arguments differ by a turn on the left and not at all on the right. -/
theorem upArg_sub_downArg {w : ℂ} (hw : w.re ≠ 0) :
    upArg w - downArg w = 2 * π * (if w.re < 0 then 1 else 0 : ℤ) := by
  have h : w * -I = -(w * I) := mul_neg w I
  rw [upArg, downArg, h]
  rcases hw.lt_or_gt with h' | h'
  · rw [arg_neg_eq_arg_add_pi_of_im_neg (by simpa using h'), if_pos h']
    push_cast
    ring
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using h'), if_neg h'.le.not_gt]
    push_cast
    ring

/-- The arcs from `-i` to `i` and back of the unit circle. -/
theorem exp_mem (t : ℝ) : ‖Complex.exp (t * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t

variable {g : ℂ → ℂ}

/-- A boundary that starts at `0`, runs on the axis to `a` and returns along the sine. -/
structure IsBigonBoundary (g : ℂ → ℂ) (a : ℝ) : Prop where
  continuousOn : ContinuousOn g (closedBall 0 1)
  start : g (-I) = 0
  finish : g I = a
  im_right : ∀ t ∈ Icc (-(π / 2)) (π / 2), (g (Complex.exp (t * I))).im = 0
  im_left : ∀ t ∈ Icc (π / 2) (3 * π / 2),
    (g (Complex.exp (t * I))).im = Real.sin (g (Complex.exp (t * I))).re

variable {a : ℝ}

/-- The translated boundary is continuous on each arc. -/
theorem IsBigonBoundary.continuous_sub (h : IsBigonBoundary g a) (q : ℂ) :
    Continuous fun t : ℝ => g (Complex.exp (t * I)) - q :=
  (h.continuousOn.comp_continuous (by fun_prop) fun t =>
    mem_closedBall_zero_iff.2 (exp_mem t).le).sub continuous_const

/-- Above both arcs, or below both, nothing turns. -/
theorem hasWinding_sub_outside (h : IsBigonBoundary g a) {q : ℂ} (hq : 1 < |q.im|) :
    HasWinding (fun z => g z - q) 0 := by
  have key : ∀ (φ : ℂ → ℝ) (s : ℝ), (∀ w : ℂ, w ≠ 0 → Complex.exp (φ w * I) = w / ‖w‖) →
      (∀ w : ℂ, 0 < s * w.im → ContinuousAt φ w) →
      (∀ t : ℝ, 0 < s * (g (Complex.exp (t * I)) - q).im) → HasWinding (fun z => g z - q) 0 := by
    intro φ s hφ hφc hs
    have hne : ∀ t : ℝ, g (Complex.exp (t * I)) - q ≠ 0 := fun t e => by
      simpa [e] using hs t
    have hc : Continuous fun t : ℝ => φ (g (Complex.exp (t * I)) - q) :=
      continuous_iff_continuousAt.2 fun t =>
        (hφc _ (hs t)).comp (f := fun t : ℝ => g (Complex.exp (t * I)) - q)
          (h.continuous_sub q).continuousAt
    refine ⟨_, _, hc.continuousOn, hc.continuousOn, fun t _ => hφ _ (hne t),
      fun t _ => hφ _ (hne t), ?_⟩
    rw [exp_three_pi_div_two_mul_I, ModelDisk.exp_neg_pi_div_two_mul_I]
    push_cast
    ring
  have hb : ∀ t : ℝ, |(g (Complex.exp (t * I))).im| ≤ 1 := by
    intro t
    obtain ⟨t', ht', e⟩ : ∃ t' ∈ Ico (-(π / 2)) (-(π / 2) + 2 * π),
        Complex.exp (t * I) = Complex.exp (t' * I) := by
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t (-(π / 2))
      refine ⟨_, hk, ?_⟩
      push_cast [zsmul_eq_mul]
      rw [add_mul, Complex.exp_add,
        show ((k : ℂ) * (2 * π)) * I = k * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I,
        mul_one]
    rw [e]
    rcases le_or_gt t' (π / 2) with h' | h'
    · simp [h.im_right t' ⟨ht'.1, h'⟩]
    · rw [h.im_left t' ⟨h'.le, by linarith [ht'.2]⟩]
      exact Real.abs_sin_le_one _
  rcases lt_abs.1 hq with hq' | hq'
  · exact key downArg (-1) (fun w hw => exp_downArg hw)
      (fun w hw => continuousAt_downArg (Or.inr (by linarith)))
      fun t => by rw [sub_im]; linarith [(abs_le.1 (hb t)).2]
  · exact key upArg 1 (fun w hw => exp_upArg hw)
      (fun w hw => continuousAt_upArg (Or.inr (by linarith)))
      fun t => by rw [sub_im]; linarith [(abs_le.1 (hb t)).1]

/-- **The turns about a point of a bigon**: one for each arch over it, with the sign of the
bigon, positive above the axis and negative below. -/
theorem hasWinding_sub (h : IsBigonBoundary g a) {x y : ℝ} (ha : Real.sin a = 0)
    (hxy : (0 < y ∧ y < Real.sin x) ∨ (Real.sin x < y ∧ y < 0)) :
    HasWinding (fun z => g z - (x + y * I))
      ((if 0 < y then 1 else -1) * ((if x < a then 1 else 0) - (if x < 0 then 1 else 0))) := by
  set q : ℂ := x + y * I with hqdef
  have hre : q.re = x := by simp [hqdef]
  have him : q.im = y := by simp [hqdef]
  have hs : Real.sin x ≠ 0 := by rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro e <;> linarith
  have hx0 : x ≠ 0 := fun e => hs (by rw [e, Real.sin_zero])
  have hxa : x ≠ a := fun e => hs (by rw [e, ha])
  set c : ℝ → ℂ := fun t => g (Complex.exp (t * I)) - q with hcdef
  have hr : ∀ t ∈ Icc (-(π / 2)) (π / 2), (c t).im = -y := fun t ht => by
    simp [hcdef, h.im_right t ht, him]
  have hl : ∀ t ∈ Icc (π / 2) (3 * π / 2), (c t).re = 0 → (c t).im = Real.sin x - y :=
    fun t ht e => by
      simp only [hcdef, sub_re, sub_im, hre, him, sub_eq_zero] at e ⊢
      rw [h.im_left t ht, e]
  have hne₁ : ∀ t ∈ Icc (-(π / 2)) (π / 2), c t ≠ 0 := fun t ht e => by
    have := hr t ht
    rw [e, zero_im] at this
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hne₂ : ∀ t ∈ Icc (π / 2) (3 * π / 2), c t ≠ 0 := fun t ht e => by
    have := hl t ht (by rw [e, zero_re])
    rw [e, zero_im] at this
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hcI : c (π / 2) = a - q := by
    simp only [hcdef, exp_pi_div_two_mul_I', h.finish]
  have hcm : c (-(π / 2)) = 0 - q := by
    simp only [hcdef, ModelDisk.exp_neg_pi_div_two_mul_I, h.start]
  have hc3 : c (3 * π / 2) = 0 - q := by
    simp only [hcdef, exp_three_pi_div_two_mul_I, h.start]
  have eA : (if ((a : ℂ) - q).re < 0 then (1 : ℤ) else 0) = 1 - (if x < a then 1 else 0) := by
    simp only [sub_re, ofReal_re, hre, sub_neg]
    rcases hxa.lt_or_gt with h' | h'
    · rw [if_neg h'.le.not_gt, if_pos h', sub_self]
    · rw [if_pos h', if_neg h'.le.not_gt, sub_zero]
  have e0 : (if ((0 : ℂ) - q).re < 0 then (1 : ℤ) else 0) = 1 - (if x < 0 then 1 else 0) := by
    simp only [sub_re, zero_re, hre, sub_neg]
    rcases hx0.lt_or_gt with h' | h'
    · rw [if_neg h'.le.not_gt, if_pos h', sub_self]
    · rw [if_pos h', if_neg h'.le.not_gt, sub_zero]
  have dA := upArg_sub_downArg (w := (a : ℂ) - q) (by simpa [hre] using sub_ne_zero.2 hxa.symm)
  have d0 := upArg_sub_downArg (w := (0 : ℂ) - q) (by simpa [hre] using hx0)
  rw [eA] at dA
  rw [e0] at d0
  have hcc : Continuous c := h.continuous_sub q
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun t => downArg (c t), fun t => upArg (c t), fun t ht => ?_, fun t ht => ?_,
      fun t ht => exp_downArg (hne₁ t ht), fun t ht => exp_upArg (hne₂ t ht), ?_⟩
    · exact ((continuousAt_downArg (Or.inr (by rw [hr t ht]; linarith))).comp
        hcc.continuousAt).continuousWithinAt
    · refine ((continuousAt_upArg ?_).comp hcc.continuousAt).continuousWithinAt
      rcases eq_or_ne (c t).re 0 with e | e
      · exact Or.inr (by rw [hl t ht e]; linarith)
      · exact Or.inl e
    · simp only [hcI, hcm, hc3, if_pos h1]
      push_cast at dA d0 ⊢
      linarith
  · refine ⟨fun t => upArg (c t), fun t => downArg (c t), fun t ht => ?_, fun t ht => ?_,
      fun t ht => exp_upArg (hne₁ t ht), fun t ht => exp_downArg (hne₂ t ht), ?_⟩
    · exact ((continuousAt_upArg (Or.inr (by rw [hr t ht]; linarith))).comp
        hcc.continuousAt).continuousWithinAt
    · refine ((continuousAt_downArg ?_).comp hcc.continuousAt).continuousWithinAt
      rcases eq_or_ne (c t).re 0 with e | e
      · exact Or.inr (by rw [hl t ht e]; linarith)
      · exact Or.inl e
    · simp only [hcI, hcm, hc3, if_neg h2.le.not_gt]
      push_cast at dA d0 ⊢
      linarith

/-- **The end of a holomorphic lift.**  It is `π` or `-π`. -/
theorem end_eq_or_eq_neg (h : IsBigonBoundary g a) (hd : DifferentiableOn ℂ g (ball 0 1))
    (ha : ∃ k : ℤ, a = π + 2 * π * k) : a = π ∨ a = -π := by
  obtain ⟨k, rfl⟩ := ha
  have hπ := Real.pi_pos
  have hsin : Real.sin (π + 2 * π * k) = 0 := by
    rw [show π + 2 * π * k = ((1 + 2 * k : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
  have key : ∀ {x y : ℝ}, ((0 < y ∧ y < Real.sin x) ∨ (Real.sin x < y ∧ y < 0)) →
      (0 : ℤ) ≤ (if 0 < y then 1 else -1) *
        ((if x < π + 2 * π * k then 1 else 0) - (if x < 0 then 1 else 0)) := by
    intro x y hxy
    obtain ⟨Z, -, hcard, -⟩ := exists_finset_zeros (h.continuousOn.sub continuousOn_const)
      (hd.sub (differentiableOn_const _)) (hasWinding_sub h hsin hxy)
    exact (Int.natCast_nonneg _).trans hcard
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rcases (Int.le_sub_one_of_lt hk).eq_or_lt with e | hk'
    · subst e
      right
      push_cast
      ring
    · have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      have h0 := key (x := π / 2 - 2 * π) (y := 1 / 2) (Or.inl ⟨by norm_num, by
        rw [Real.sin_sub_two_pi, Real.sin_pi_div_two]; norm_num⟩)
      rw [if_pos (by norm_num : (0 : ℝ) < 1 / 2), if_neg (by nlinarith), if_pos (by linarith)] at h0
      norm_num at h0
  · left
    simp [hk]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 := key (x := 3 * π / 2) (y := -(1 / 2)) (Or.inr ⟨by
      rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]; norm_num,
      by norm_num⟩)
    rw [if_neg (by norm_num : ¬ (0 : ℝ) < -(1 / 2)), if_pos (by nlinarith),
      if_neg (by linarith)] at h0
    norm_num at h0

/-- **A holomorphic lift takes the lifts of a point of the upper bigon once, simply.** -/
theorem eq_and_deriv_ne_zero (h : IsBigonBoundary g a) (hd : DifferentiableOn ℂ g (ball 0 1))
    (ha : ∃ k : ℤ, a = π + 2 * π * k) {x y : ℝ} (hx : x ∈ Ioo 0 π)
    (hy : y ∈ Ioo 0 (Real.sin x)) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1)
    (hval : AngleTorus.proj (g ζ) = AngleTorus.proj (x + y * I)) :
    ‖ζ‖ < 1 ∧ deriv g ζ ≠ 0 ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      AngleTorus.proj (g z) = AngleTorus.proj (x + y * I) → z = ζ := by
  have hπ := Real.pi_pos
  have hsa : Real.sin a = 0 := by
    rcases end_eq_or_eq_neg h hd ha with rfl | rfl <;> simp
  -- the value is the lift in the arch between the ends
  have hlift : ∀ z ∈ closedBall (0 : ℂ) 1,
      AngleTorus.proj (g z) = AngleTorus.proj (x + y * I) → g z = x + y * I ∧ a = π := by
    intro z hz e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd e)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hm hn
    have hy1 : y < 1 := hy.2.trans_le (Real.sin_le_one x)
    obtain rfl : n = 0 := by
      by_contra hn0
      have hbig : 1 < |(g z).im| := by
        rcases Int.lt_or_gt_of_ne hn0 with hn' | hn'
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn'
          rw [hn, abs_of_neg (by nlinarith [Real.pi_gt_three, hy.1])]
          nlinarith [Real.pi_gt_three, hy.1]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
          rw [hn, abs_of_pos (by nlinarith [Real.pi_gt_three, hy.1])]
          nlinarith [Real.pi_gt_three, hy.1]
      obtain ⟨Z, hZ, hcard, -⟩ := exists_finset_zeros (G := fun w => g w - g z)
        (h.continuousOn.sub continuousOn_const) (hd.sub (differentiableOn_const _))
        (hasWinding_sub_outside h hbig)
      exact absurd ((hZ z hz).1 (sub_self _)) fun hm' =>
        absurd (Finset.card_pos.2 ⟨z, hm'⟩) (by omega)
    have hq : g z = ((x + m * (2 * π) : ℝ) : ℂ) + y * I := by
      apply Complex.ext <;> simp [hm, hn]
    obtain ⟨Z, hZ, hcard, -⟩ := exists_finset_zeros (G := fun w => g w - g z)
      (h.continuousOn.sub continuousOn_const) (hd.sub (differentiableOn_const _))
      (hq ▸ hasWinding_sub h hsa (Or.inl ⟨hy.1, by rw [Real.sin_add_int_mul_two_pi]; exact hy.2⟩))
    have hpos : 0 < Z.card := Finset.card_pos.2 ⟨z, (hZ z hz).1 (sub_self _)⟩
    rw [if_pos hy.1] at hcard
    have : m = 0 ∧ a = π := by
      rcases end_eq_or_eq_neg h hd ha with rfl | rfl
      · refine ⟨?_, rfl⟩
        by_contra hm0
        rcases Int.lt_or_gt_of_ne hm0 with hm' | hm'
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
          rw [if_pos (by nlinarith [hx.1, hx.2]), if_pos (by nlinarith [hx.2])] at hcard
          omega
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
          rw [if_neg (by nlinarith [hx.1]), if_neg (by nlinarith [hx.1])] at hcard
          omega
      · exfalso
        rcases le_or_gt 0 m with hm' | hm'
        · have : (0 : ℝ) ≤ m := by exact_mod_cast hm'
          rw [if_neg (by nlinarith [hx.1]), if_neg (by nlinarith [hx.1])] at hcard
          omega
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
          rw [if_pos (by nlinarith [hx.2]), if_pos (by nlinarith [hx.2])] at hcard
          omega
    refine ⟨?_, this.2⟩
    rw [hq, this.1]
    simp
  obtain ⟨hg, rfl⟩ := hlift ζ hζ hval
  have hwind := hasWinding_sub h hsa (x := x) (y := y) (Or.inl ⟨hy.1, hy.2⟩)
  rw [if_pos hy.1, if_pos hx.2, if_neg hx.1.le.not_gt] at hwind
  obtain ⟨h1, h2, h3⟩ := deriv_ne_zero_of_hasWinding_one
    (G := fun z => g z - (x + y * I)) (h.continuousOn.sub continuousOn_const)
    (hd.sub (differentiableOn_const _)) (by simpa using hwind) hζ (sub_eq_zero.2 hg)
  refine ⟨h1, ?_, fun z hz e => h3 z hz (sub_eq_zero.2 (hlift z hz e).1)⟩
  rwa [deriv_sub_const] at h2

/-! ### The discs -/

/-- The lift of a holomorphic disc from the crossing at the angle `0` to the one at `π`. -/
theorem exists_lift {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p}
    (hJ : ∀ s p (w : Fin 1 → ℂ), J s p w = I • w)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hW : IsWhitneyDisk (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      SineBigon.startGenerator.1 SineBigon.finishGenerator.1 v)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) J v) :
    ∃ (g : ℂ → ℂ) (a : ℝ), IsBigonBoundary g a ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      (∃ k : ℤ, a = π + 2 * π * k) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension v z = single (AngleTorus.proj (g z)) := by
  obtain ⟨X, Y, hp, hX0, hXI, hYr, hYl⟩ := SineBigon.exists_planeLift hW
  set w : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z => (X z : ℂ) + (Y z : ℂ) * I, by fun_prop⟩ with hwdef
  have hpw : ∀ z, v z = single (AngleTorus.proj (w z)) := fun z =>
    (hp z).trans (congrArg single (AngleTorus.proj_ofReal_add _ _).symm)
  let entry : C(SymmetricProductSpace AngleTorus 1, AngleTorus) :=
    ⟨fun x => TorusModel.symmDiffeomorph.symm x 0,
      (continuous_apply 0).comp TorusModel.symmDiffeomorph.symm.continuous⟩
  have hc : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω entry :=
    TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff
  have hr : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) ∞ entry :=
    fun x => ⟨(hc x).1, ((hc x).2.restrict_scalars ℝ).of_le le_top⟩
  have hI : ∀ x (u : Fin 1 → ℂ),
      (show ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) entry x (I • u)) =
        I * (show ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) entry x u) := by
    intro x u
    have h := (hc.mdifferentiable (by simp) x).hasMFDerivAt
    set D : (Fin 1 → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) entry x
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) x entry) D
        (range 𝓘(ℂ, Fin 1 → ℂ)) (extChartAt 𝓘(ℂ, Fin 1 → ℂ) x x) := h.2
    rw [(show HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) entry x (D.restrictScalars ℝ) from
      ⟨h.1, h2.restrictScalars ℝ⟩).mfderiv]
    exact D.map_smul I u
  have hext : diskExtension (entry.comp v) = entry ∘ diskExtension v :=
    funext (MaslovTransport.diskExtension_comp _ v)
  have hlift : ∀ z, AngleTorus.proj (w z) = entry.comp v z := fun z => by
    rw [ContinuousMap.comp_apply, hpw z]
    exact (congrFun (TorusModel.symmDiffeomorph.symm_apply_apply
      fun _ : Fin 1 => AngleTorus.proj (w z)) 0).symm
  have hol : IsHolomorphicDisk 𝓘(ℝ, ℂ)
      (fun (_ : ℝ) (p : AngleTorus) =>
        ((I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ))
      (entry.comp v) := by
    refine ⟨hext ▸ hr.comp_contMDiffOn hv.1, fun z hz => ?_⟩
    rw [hext, mfderiv_comp z (hr.mdifferentiable (by simp) _)
      ((hv.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))]
    exact (congrArg _ ((hv.2 z hz).trans (hJ _ _ _))).trans (hI _ _)
  have hd := (TorusDisk.isHolomorphicDisk_iff (fun _ _ _ => rfl) hlift).1 hol
  have hin : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h.le
  have hmI : -I ∈ closedBall (0 : ℂ) 1 := hin (by simp)
  have hpI : I ∈ closedBall (0 : ℂ) 1 := hin (by simp)
  have hY : Y ⟨-I, hmI⟩ = 0 ∧ Y ⟨I, hpI⟩ = 0 :=
    ⟨hYr _ (by simp) (by simp), hYr _ (by simp) (by simp)⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hXI ⟨I, hpI⟩ rfl)
  refine ⟨diskExtension w, X ⟨I, hpI⟩, ⟨PlaneModel.continuousOn_diskExtension w, ?_, ?_, ?_, ?_⟩,
    hd, ⟨k, by rw [hk]; ring⟩, fun z hz => ?_⟩
  · rw [PlaneModel.diskExtension_of_mem w hmI]
    simp [hwdef, hX0 ⟨-I, hmI⟩ rfl, hY.1]
  · rw [PlaneModel.diskExtension_of_mem w hpI]
    simp [hwdef, hY.2]
  · intro t ht
    rw [PlaneModel.diskExtension_of_mem w (hin (exp_mem t))]
    simp only [hwdef, ContinuousMap.coe_mk, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
      I_re, mul_zero, add_zero, zero_add]
    exact hYr _ (exp_mem t) (by rw [exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
  · intro t ht
    rw [PlaneModel.diskExtension_of_mem w (hin (exp_mem t))]
    simp only [hwdef, ContinuousMap.coe_mk, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
      I_re, mul_zero, add_zero, zero_add, add_re, mul_re, sub_self]
    exact hYl _ (exp_mem t) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  · rw [PlaneModel.diskExtension_of_mem w hz, diskExtension, dif_pos hz]
    exact hpw _

/-- **A holomorphic disc crosses a point of the upper bigon once at most, transversally and
positively.** -/
theorem isTransverseCrossing_bigon {J : ℝ → ∀ p : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p}
    (hJ : ∀ s p (w : Fin 1 → ℂ), J s p w = I • w)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hW : IsWhitneyDisk (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      SineBigon.startGenerator.1 SineBigon.finishGenerator.1 v)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) J v) {x y : ℝ} (hx : x ∈ Ioo 0 π)
    (hy : y ∈ Ioo 0 (Real.sin x)) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1)
    (hmeet : diskExtension v ζ = single (AngleTorus.proj (x + y * I))) :
    IsTransverseCrossing SymmetricProductSpace.mk (AngleTorus.proj (x + y * I)) v ζ 1 ∧
      ‖ζ‖ < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
        diskExtension v z = single (AngleTorus.proj (x + y * I)) → z = ζ := by
  obtain ⟨g, a, hg, hd, ha, hgv⟩ := exists_lift hJ hW hv
  have hproj : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 →
      diskExtension v z = single (AngleTorus.proj (x + y * I)) →
      AngleTorus.proj (g z) = AngleTorus.proj (x + y * I) := fun hz e =>
    SineBigon.single_injective ((hgv _ hz).symm.trans e)
  obtain ⟨hζ1, hder, huniq⟩ := eq_and_deriv_ne_zero hg hd ha hx hy hζ (hproj hζ hmeet)
  refine ⟨⟨fun p hp => ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩, fun z => AngleTorus.proj (g z),
    (deriv g ζ) • ContinuousLinearMap.id ℝ ℂ, hproj hζ hmeet, ?_, ?_, ?_, Or.inl rfl, ?_⟩,
    hζ1, fun z hz e => huniq z hz (hproj hz e)⟩
  · exact congrFun (TorusModel.mk_injective (hp.trans hmeet)) 0
  · exact AngleTorus.continuous_proj.continuousAt.comp
      (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ1))).continuousAt
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ1)] with z hz
    exact ⟨fun _ => AngleTorus.proj (g z), (hgv z (ball_subset_closedBall hz)).symm, 0, rfl⟩
  · have hgd := hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ1))
    obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj (x + y * I)) (g ζ)
      (by rw [hproj hζ hmeet]; exact mem_chart_source ℂ _)
    have hL : HasFDerivAt g (deriv g ζ • ContinuousLinearMap.id ℝ ℂ) ζ := by
      refine (hgd.hasDerivAt.complexToReal_fderiv).congr_fderiv ?_
      ext w
      simp [mul_comm]
    exact (hL.add_const c).congr_of_eventuallyEq (hgd.continuousAt.eventually hc)
  · rw [clm_det_smul]
    simp [ContinuousLinearMap.det, Complex.normSq_pos.2 hder]

end FloerTheory.BigonDiscs
