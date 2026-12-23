/-
Coordinates of a ball in which two arcs are straight strands.
-/
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Ring

/-!
# Coordinates of the ball of a ring

In the ball across a ring the zeros of `smoothHole` are two arcs.  The ball has coordinates in the
product of the line and the plane in which they are the strands over `i` and `-i`.

## Main definitions

* `FurtherProofs.PropertyP.IsStrandMap F G`: the map `F` from the product of the line and the
  plane to the ball, with its inverse `G`.

## Main results

* `FurtherProofs.PropertyP.exists_isStrandMap`
-/

open scoped ContDiff ComplexConjugate Topology
open Set Filter Complex Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The map `F` carries the product of the line and the plane to the ball of radius two, and the
strands over `i` and `-i` to the zeros of `smoothHole`. -/
structure IsStrandMap (F G : ℝ × ℂ → ℝ × ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ F
  contDiffOn_symm : ContDiffOn ℝ ∞ G {q | q.1 ^ 2 + ‖q.2‖ ^ 2 < 4}
  lt_four (p : ℝ × ℂ) : (F p).1 ^ 2 + ‖(F p).2‖ ^ 2 < 4
  left_inv (p : ℝ × ℂ) : G (F p) = p
  right_inv (q : ℝ × ℂ) : q.1 ^ 2 + ‖q.2‖ ^ 2 < 4 → F (G q) = q
  apply_reflect (p : ℝ × ℂ) : F (p.1, -conj p.2) = ((F p).1, -conj (F p).2)
  exists_pos (p : ℝ × ℂ) : ∃ r : ℝ, 0 < r ∧ (F p).2 = r * p.2
  hole_eq_zero (p : ℝ × ℂ) : p.2 = I ∨ p.2 = -I → smoothHole (Real.exp (F p).1, (F p).2) = 0
  hole_div_mem (p : ℝ × ℂ) : p.2 ≠ I → p.2 ≠ -I →
    smoothHole (Real.exp (F p).1, (F p).2) / (p.2 ^ 2 + 1) ∈ slitPlane

/-! ### The distance of the arcs from the axis -/

private theorem exists_inverse {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hd : ∀ t, 0 < deriv v t)
    (hs : Surjective v) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ ∀ t, v (w t) = t := by
  let e := (strictMono_of_deriv_pos hd).orderIsoOfSurjective v hs
  exact ⟨e.symm, e.toHomeomorph.contDiff_symm_deriv (f' := deriv v) (fun t => (hd t).ne')
    (fun t => (hv.differentiable (by simp) t).hasDerivAt) hv, e.apply_symm_apply⟩

/-- The distance of the zeros from the axis. -/
private theorem exists_width : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ x, 0 < s x) ∧
    ∀ x, s x ^ 2 = x ^ 2 + Real.smoothTransition (2 - x ^ 2 - s x ^ 2) / 2 := by
  let v (t : ℝ) : ℝ := t - Real.smoothTransition (2 - t) / 2
  have hv : ContDiff ℝ ∞ v := contDiff_id.sub
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).div_const 2)
  have hd : ∀ t, 0 < deriv v t := fun t => by
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - t)) (2 - t) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt v (1 - deriv Real.smoothTransition (2 - t) * (-1) / 2) t :=
      (hasDerivAt_id t).sub ((h1.comp t ((hasDerivAt_id t).const_sub 2)).div_const 2)
    rw [h2.deriv]
    linarith [Real.smoothTransition.monotone.deriv_nonneg (x := 2 - t)]
  have h0 : ∀ t, t - 1 / 2 ≤ v t ∧ v t ≤ t := fun t =>
    ⟨sub_le_sub_left (by linarith [Real.smoothTransition.le_one (2 - t)]) t,
      sub_le_self t (by linarith [Real.smoothTransition.nonneg (2 - t)])⟩
  have hs : Surjective v := hv.continuous.surjective
    (tendsto_atTop_mono (fun t => (h0 t).1) (tendsto_atTop_add_const_right _ (-(1 / 2)) tendsto_id))
    (tendsto_atBot_mono (fun t => (h0 t).2) tendsto_id)
  obtain ⟨w, hw, hvw⟩ := exists_inverse hv hd hs
  have hm : StrictMono v := strictMono_of_deriv_pos hd
  have h1 : ∀ x : ℝ, 0 < w (2 * x ^ 2) - x ^ 2 := fun x => by
    rw [sub_pos, ← hm.lt_iff_lt, hvw]
    rcases eq_or_ne x 0 with rfl | hx
    · have h2 : Real.smoothTransition (2 - 0 ^ 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      show (0 : ℝ) ^ 2 - Real.smoothTransition (2 - 0 ^ 2) / 2 < _
      rw [h2]
      norm_num
    · have := (h0 (x ^ 2)).2
      have := sq_pos_of_ne_zero hx
      linarith
  refine ⟨fun x => √(w (2 * x ^ 2) - x ^ 2), ?_, fun x => Real.sqrt_pos.2 (h1 x), fun x => ?_⟩
  · exact ((hw.comp (contDiff_const.mul (contDiff_id.pow 2))).sub (contDiff_id.pow 2)).sqrt
      fun x => (h1 x).ne'
  · have h2 : w (2 * x ^ 2) - Real.smoothTransition (2 - w (2 * x ^ 2)) / 2 = 2 * x ^ 2 := hvw _
    rw [Real.sq_sqrt (h1 x).le, sub_sub, add_sub_cancel]
    linarith

/-! ### The squeeze to the ball -/

/-- The factors of a radial map to the ball of radius two and of its inverse, as functions of the
square of the radius. -/
private theorem exists_factor : ∃ k l : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ContDiffOn ℝ ∞ l (Iio 4) ∧
    (∀ t, 0 < k t) ∧ (∀ t < 4, 0 < l t) ∧ (∀ t ≤ 3, k t = 1) ∧ (∀ t, 3 < t → 3 < k t ^ 2 * t) ∧
    (∀ t, k t ^ 2 * t < 4) ∧ (∀ t, l (k t ^ 2 * t) * k t = 1) ∧
    ∀ t < 4, k (l t ^ 2 * t) * l t = 1 := by
  obtain ⟨ψ, σ, hψ, hσ, hb, hl, hr, hid, hray⟩ :=
    Manifold.exists_radialSqueeze (E := ℝ) (b := 4) (c := 3) (by norm_num) (by norm_num)
  have hid' : ∀ t, 0 ≤ t → t ≤ 3 → ψ t = t := fun t h0 h1 => hid t (by rwa [Real.norm_of_nonneg h0])
  have h1 : ∀ t, 3 < t → 3 < ψ t := fun t ht => by
    obtain ⟨r, hr0, h2⟩ := hray t
    by_contra! h3
    have h4 : 0 ≤ ψ t := h2 ▸ (mul_pos hr0 (by linarith : 0 < t)).le
    have h5 := congrArg σ (hid' _ h4 h3)
    rw [hl, hl] at h5
    linarith
  have h2 : ∀ t, 3 < t → t < 4 → 3 < σ t := fun t ht ht' => by
    have h3 := hr t (by rwa [Real.norm_of_nonneg (by linarith)])
    obtain ⟨r, hr0, h4⟩ := hray (σ t)
    by_contra! h5
    have h6 : 0 ≤ σ t := by
      by_contra! h7
      have h8 : r * σ t < 0 := mul_neg_of_pos_of_neg hr0 h7
      rw [h3, smul_eq_mul] at h4
      linarith
    rw [hid' _ h6 h5] at h3
    linarith
  let k (t : ℝ) : ℝ := if t ≤ 3 then 1 else √(ψ t / t)
  let l (t : ℝ) : ℝ := if t ≤ 3 then 1 else √(σ t / t)
  have hk : ∀ t, t ≤ 3 → k t = 1 := fun t ht => if_pos ht
  have hk' : ∀ t, 3 < t → k t = √(ψ t / t) := fun t ht => if_neg ht.not_ge
  have hl1 : ∀ t, t ≤ 3 → l t = 1 := fun t ht => if_pos ht
  have hl' : ∀ t, 3 < t → l t = √(σ t / t) := fun t ht => if_neg ht.not_ge
  have h3 : ∀ t, 3 < t → k t ^ 2 * t = ψ t := fun t ht => by
    rw [hk' t ht, Real.sq_sqrt (div_pos (by linarith [h1 t ht]) (by linarith)).le,
      div_mul_cancel₀ _ (by linarith)]
  have h4 : ∀ t, 3 < t → t < 4 → l t ^ 2 * t = σ t := fun t ht ht' => by
    rw [hl' t ht, Real.sq_sqrt (div_pos (by linarith [h2 t ht ht']) (by linarith)).le,
      div_mul_cancel₀ _ (by linarith)]
  -- the factors are smooth
  have h5 : ∀ {f m : ℝ → ℝ} {t : ℝ}, (∀ x, 0 ≤ x → x ≤ 3 → f x = x) → (∀ x, x ≤ 3 → m x = 1) →
      (∀ x, 3 < x → m x = √(f x / x)) → 0 < f t → 3 ≤ t → ContDiffAt ℝ ∞ f t →
        ContDiffAt ℝ ∞ m t := fun {f m t} h6 h7 h8 h9 ht hf => by
    refine ((hf.div contDiffAt_id (by simp; linarith)).sqrt
      (div_pos h9 (by simp; linarith)).ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 2 < t by linarith)] with x hx
    rcases le_or_gt x 3 with h10 | h10
    · have hx' : 0 < x := two_pos.trans hx
      show m x = √(f x / x)
      rw [h7 x h10, h6 x hx'.le h10, div_self hx'.ne', Real.sqrt_one]
    · exact h8 x h10
  have h6 : ∀ {m : ℝ → ℝ} {t : ℝ}, (∀ x, x ≤ 3 → m x = 1) → t < 3 → ContDiffAt ℝ ∞ m t :=
    fun {m t} h7 ht => (contDiffAt_const (c := 1)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht] with x hx using h7 x (le_of_lt hx))
  have h7 : ∀ x, 0 ≤ x → x ≤ 3 → σ x = x := fun x h0 hx => by
    have h8 := congrArg σ (hid' x h0 hx)
    rw [hl] at h8
    exact h8.symm
  have h8 : ∀ t, 3 ≤ t → 0 < ψ t := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hid' 3 (by norm_num) le_rfl]
      norm_num
    · linarith [h1 t ht]
  have h9 : ∀ t, 3 ≤ t → t < 4 → 0 < σ t := fun t ht ht' => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [h7 3 (by norm_num) le_rfl]
      norm_num
    · linarith [h2 t ht ht']
  refine ⟨k, l, contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => ContDiffAt.contDiffWithinAt ?_,
    fun t => ?_, fun t ht => ?_, hk, fun t ht => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t 3 with ht | ht
    · exact h6 hk ht
    · exact h5 hid' hk hk' (h8 t ht) ht hψ.contDiffAt
  · rcases lt_or_ge t 3 with ht' | ht'
    · exact h6 hl1 ht'
    · exact h5 h7 hl1 hl' (h9 t ht' ht) ht' (hσ.contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (by rwa [Real.norm_of_nonneg (by linarith)]))))
  · rcases le_or_gt t 3 with ht | ht
    · rw [hk t ht]
      exact one_pos
    · rw [hk' t ht]
      exact Real.sqrt_pos.2 (div_pos (h8 t ht.le) (by linarith))
  · rcases le_or_gt t 3 with ht' | ht'
    · rw [hl1 t ht']
      exact one_pos
    · rw [hl' t ht']
      exact Real.sqrt_pos.2 (div_pos (h9 t ht'.le ht) (by linarith))
  · rw [h3 t ht]
    exact h1 t ht
  · rcases le_or_gt t 3 with ht | ht
    · rw [hk t ht]
      linarith
    · rw [h3 t ht]
      exact (le_abs_self _).trans_lt (hb t)
  · rcases le_or_gt t 3 with ht | ht
    · rw [hk t ht, one_pow, one_mul, mul_one, hl1 t ht]
    · rw [h3 t ht, hl' _ (h1 t ht), hl, hk' t ht, ← Real.sqrt_mul
        (div_pos (by linarith) (h8 t ht.le)).le, div_mul_div_cancel₀ (h8 t ht.le).ne',
        div_self (by linarith), Real.sqrt_one]
  · rcases le_or_gt t 3 with ht' | ht'
    · rw [hl1 t ht', one_pow, one_mul, mul_one, hk t ht']
    · rw [h4 t ht' ht, hk' _ (h2 t ht' ht), hr t (by rwa [Real.norm_of_nonneg (by linarith)]),
        hl' t ht', ← Real.sqrt_mul (div_pos (by linarith) (h9 t ht'.le ht)).le,
        div_mul_div_cancel₀ (h9 t ht'.le ht).ne', div_self (by linarith), Real.sqrt_one]

/-! ### The zeros -/

/-- The function in the coordinates of the ball. -/
private theorem smoothHole_exp (x : ℝ) (z : ℂ) : smoothHole (Real.exp x, z) =
    z ^ 2 + (x ^ 2 + Real.smoothTransition (2 - x ^ 2 - ‖z‖ ^ 2) / 2 : ℝ) := by
  rw [smoothHole, ringBump]
  simp only [norm_real, Real.norm_eq_abs, Real.abs_exp, Real.log_exp]
  push_cast
  ring

/-- The function and the equation of the strands have nearly the same angle. -/
private theorem smoothHole_div_mem {s x : ℝ} (hs : 0 < s)
    (h : s ^ 2 = x ^ 2 + Real.smoothTransition (2 - x ^ 2 - s ^ 2) / 2) {z : ℂ} (h1 : z ≠ I)
    (h2 : z ≠ -I) : smoothHole (Real.exp x, s * z) / (z ^ 2 + 1) ∈ slitPlane := by
  have h3 : z ^ 2 + 1 ≠ 0 := fun h3 => by
    have h4 : (z - I) * (z + I) = 0 := by linear_combination h3 - I_sq
    rcases mul_eq_zero.1 h4 with h4 | h4
    exacts [h1 (sub_eq_zero.1 h4), h2 (eq_neg_of_add_eq_zero_left h4)]
  by_contra h4
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h4
  rw [smoothHole_exp] at h4
  set a : ℝ := x ^ 2 + Real.smoothTransition (2 - x ^ 2 - ‖s * z‖ ^ 2) / 2 with ha
  set r := ((s * z) ^ 2 + a) / (z ^ 2 + 1) with hr
  have h5 : (s * z) ^ 2 + a = r.re * (z ^ 2 + 1) := by
    have h6 : r = r.re := Complex.ext rfl h4.2
    rw [← h6, hr, div_mul_cancel₀ _ h3]
  have h6 : 0 < s ^ 2 - r.re := by
    have := pow_pos hs 2
    linarith [h4.1]
  have h7 : z ^ 2 = (-((a - r.re) / (s ^ 2 - r.re)) : ℝ) := by
    have h8 : ((s ^ 2 - r.re : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h6.ne'
    rw [ofReal_neg, ofReal_div, eq_neg_iff_add_eq_zero, ← mul_left_inj' h8, add_mul,
      div_mul_cancel₀ _ h8, zero_mul]
    push_cast
    linear_combination h5
  have h8 : 0 ≤ a := by
    have := Real.smoothTransition.nonneg (2 - x ^ 2 - ‖s * z‖ ^ 2)
    positivity
  have h9 : ‖z‖ ^ 2 * (s ^ 2 - r.re) = a - r.re := by
    rw [← norm_pow, h7, norm_real, norm_neg, Real.norm_of_nonneg (div_nonneg (by linarith [h4.1])
      h6.le), div_mul_cancel₀ _ h6.ne']
  have h10 : ‖s * z‖ ^ 2 = s ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le, mul_pow]
  rw [h10] at ha
  rcases lt_trichotomy (‖z‖ ^ 2) 1 with h11 | h11 | h11
  · have h12 := Real.smoothTransition.monotone (show 2 - x ^ 2 - s ^ 2 ≤
      2 - x ^ 2 - s ^ 2 * ‖z‖ ^ 2 by nlinarith)
    nlinarith
  · rw [h11, one_mul] at h9
    rw [← h9, div_self h6.ne', ofReal_neg, ofReal_one] at h7
    exact h3 (by rw [h7, neg_add_cancel])
  · have h12 := Real.smoothTransition.monotone (show 2 - x ^ 2 - s ^ 2 * ‖z‖ ^ 2 ≤
      2 - x ^ 2 - s ^ 2 by nlinarith)
    nlinarith

/-- The function is homogeneous outside the inner part of the ball. -/
private theorem smoothHole_mul {k x : ℝ} {z : ℂ} (h : k = 1 ∨ 2 < x ^ 2 + ‖z‖ ^ 2 ∧
    2 < k ^ 2 * (x ^ 2 + ‖z‖ ^ 2)) : smoothHole (Real.exp (k * x), k * z) =
      (k ^ 2 : ℝ) * smoothHole (Real.exp x, z) := by
  rcases h with rfl | ⟨h1, h2⟩
  · simp
  · have h3 : ‖k * z‖ ^ 2 = k ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [smoothHole_exp, smoothHole_exp, h3, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    push_cast
    ring

/-- **Coordinates of the ball** in which the zeros are straight strands. -/
theorem exists_isStrandMap : ∃ F G, IsStrandMap F G := by
  obtain ⟨s, hs, hs0, hs1⟩ := exists_width
  obtain ⟨k, l, hk, hl, hk0, hl0, hk1, hk2, hk3, hlk, hkl⟩ := exists_factor
  let ν (q : ℝ × ℂ) : ℝ := q.1 ^ 2 + ‖q.2‖ ^ 2
  let E (p : ℝ × ℂ) : ℝ × ℂ := (p.1, s p.1 * p.2)
  let F (p : ℝ × ℂ) : ℝ × ℂ := (k (ν (E p)) * p.1, k (ν (E p)) * (s p.1 * p.2))
  let G (q : ℝ × ℂ) : ℝ × ℂ :=
    (l (ν q) * q.1, (s (l (ν q) * q.1) : ℂ)⁻¹ * (l (ν q) * q.2))
  have hν : ContDiff ℝ ∞ ν := (contDiff_fst.pow 2).add (contDiff_snd.norm_sq ℝ)
  have hE : ContDiff ℝ ∞ E :=
    contDiff_fst.prodMk ((ofRealCLM.contDiff.comp (hs.comp contDiff_fst)).mul contDiff_snd)
  have h0 : ∀ (a x : ℝ) (z : ℂ), ν (a * x, a * z) = a ^ 2 * ν (x, z) := fun a x z => by
    show (a * x) ^ 2 + ‖a * z‖ ^ 2 = a ^ 2 * (x ^ 2 + ‖z‖ ^ 2)
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_add]
  have h1 : ∀ p, ν (F p) = k (ν (E p)) ^ 2 * ν (E p) := fun p => h0 _ _ _
  have h2 : ∀ p, smoothHole (Real.exp (F p).1, (F p).2) =
      (k (ν (E p)) ^ 2 : ℝ) * smoothHole (Real.exp p.1, s p.1 * p.2) := fun p => by
    refine smoothHole_mul ?_
    rcases le_or_gt (ν (E p)) 3 with h3 | h3
    · exact .inl (hk1 _ h3)
    · exact .inr ⟨by linarith, by linarith [hk2 _ h3]⟩
  have hs' : ∀ x, (s x : ℂ) ≠ 0 := fun x => ofReal_ne_zero.2 (hs0 x).ne'
  refine ⟨F, G, ?_, ?_, fun p => (h1 p).trans_lt (hk3 _), fun p => ?_, fun q hq => ?_, fun p => ?_,
    fun p => ⟨k (ν (E p)) * s p.1, mul_pos (hk0 _) (hs0 _), by push_cast; ring⟩,
    fun p hp => ?_, fun p h3 h4 => ?_⟩
  · have h3 : ContDiff ℝ ∞ fun p => k (ν (E p)) := hk.comp (hν.comp hE)
    exact (h3.mul contDiff_fst).prodMk ((ofRealCLM.contDiff.comp h3).mul (contDiff_snd.comp hE))
  · have h3 : ContDiffOn ℝ ∞ (fun q => l (ν q)) {q | q.1 ^ 2 + ‖q.2‖ ^ 2 < 4} :=
      hl.comp hν.contDiffOn fun q hq => hq
    have h4 := h3.mul contDiff_fst.contDiffOn
    exact h4.prodMk (((ofRealCLM.contDiff.comp_contDiffOn (hs.comp_contDiffOn h4)).inv
      fun q _ => hs' _).mul ((ofRealCLM.contDiff.comp_contDiffOn h3).mul contDiff_snd.contDiffOn))
  · have h3 : l (ν (F p)) * k (ν (E p)) = 1 := by rw [h1, hlk]
    have h4 : l (ν (F p)) * (k (ν (E p)) * p.1) = p.1 := by rw [← mul_assoc, h3, one_mul]
    refine Prod.ext h4 ?_
    show ((s (l (ν (F p)) * (k (ν (E p)) * p.1)) : ℂ))⁻¹ *
      (l (ν (F p)) * (k (ν (E p)) * (s p.1 * p.2))) = p.2
    rw [h4, ← mul_assoc (l _ : ℂ), ← ofReal_mul, h3, ofReal_one, one_mul,
      inv_mul_cancel_left₀ (hs' _)]
  · have h3 : E (G q) = (l (ν q) * q.1, l (ν q) * q.2) :=
      Prod.ext rfl (mul_inv_cancel_left₀ (hs' _) _)
    have h4 : k (ν (E (G q))) * l (ν q) = 1 := by
      rw [h3, h0]
      exact hkl _ hq
    refine Prod.ext ?_ ?_
    · show k (ν (E (G q))) * (l (ν q) * q.1) = q.1
      rw [← mul_assoc, h4, one_mul]
    · show k (ν (E (G q))) * (E (G q)).2 = q.2
      generalize k (ν (E (G q))) = t at h4
      rw [h3, ← mul_assoc, ← ofReal_mul, h4, ofReal_one, one_mul]
  · have h3 : ν (E (p.1, -conj p.2)) = ν (E p) := by
      show _ + ‖(s p.1 : ℂ) * -conj p.2‖ ^ 2 = _ + ‖(s p.1 : ℂ) * p.2‖ ^ 2
      rw [norm_mul, norm_neg, norm_conj, norm_mul]
    show (k (ν (E (p.1, -conj p.2))) * p.1, (k (ν (E (p.1, -conj p.2))) : ℂ) *
      (s p.1 * -conj p.2)) = (k (ν (E p)) * p.1, -conj ((k (ν (E p)) : ℂ) * (s p.1 * p.2)))
    rw [h3, map_mul, map_mul, conj_ofReal, conj_ofReal, mul_neg, mul_neg]
  · have h3 : p.2 ^ 2 = -1 := by rcases hp with h | h <;> simp [h]
    have h4 : ‖p.2‖ = 1 := by rcases hp with h | h <;> simp [h]
    rw [h2, smoothHole_exp, norm_mul, h4, mul_one, norm_real, Real.norm_of_nonneg (hs0 _).le,
      ← hs1, mul_pow, h3]
    push_cast
    ring
  · rw [h2, mul_div_assoc]
    have h5 := smoothHole_div_mem (hs0 p.1) (hs1 p.1) h3 h4
    rw [mem_slitPlane_iff] at h5 ⊢
    rw [re_ofReal_mul, im_ofReal_mul]
    exact h5.imp (mul_pos (pow_pos (hk0 _) 2)) (mul_ne_zero (pow_pos (hk0 _) 2).ne')

end FurtherProofs.PropertyP
