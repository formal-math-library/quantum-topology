/-
Curves in space that are tilted and straightened near one end.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.EndFamily

/-!
# Tilted and straightened curves

A curve in space that ends on a horizontal plane, with a horizontal framing vector there, is made
vertical near its end: it is tilted a little, and its points over the plane are passed more slowly.

## Main statements

* `FurtherNotions.SurfaceEmbedding.exists_pace_tilt`: the pace and the additional height.
* `FurtherNotions.SurfaceEmbedding.exists_cone`: a velocity stays independent of the framing on the way.
-/

open FurtherNotions.SurfaceDeformation
open Set Function
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.SurfaceEmbedding

/-- The identity of the line near the point `a`, cut off at the distance `2 w`, with a bound of the
derivatives that does not depend on `w`. -/
theorem exists_hump : ∃ L : ℝ, 0 ≤ L ∧ ∀ a w : ℝ, 0 < w → ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧
    (∀ s, |s - a| ≤ w → k s = s - a) ∧ (∀ s, 2 * w ≤ |s - a| → k s = 0) ∧
    (∀ s, ∃ q ∈ Icc (0 : ℝ) 1, k s = q * (s - a)) ∧ ∀ s, deriv k s ∈ Icc (-L) 1 := by
  obtain ⟨χ, hχ, h01, h1, h0, L, hL⟩ := exists_plateau
  refine ⟨L, ?_, fun a w hw => ⟨fun s => χ ((s - a) / w) * (s - a), ?_, fun s hs => ?_,
    fun s hs => ?_, fun s => ⟨_, h01 _, rfl⟩, fun s => ?_⟩⟩
  · have := hL 0
    linarith [this.1, this.2]
  · have h2 : ContDiff ℝ ∞ fun s : ℝ => s - a := contDiff_id.sub contDiff_const
    exact (hχ.comp (h2.div_const w)).mul h2
  · have : |(s - a) / w| ≤ 1 := by rwa [abs_div, abs_of_pos hw, div_le_one hw]
    simp [h1 _ this]
  · have : 2 ≤ |(s - a) / w| := by rwa [abs_div, abs_of_pos hw, le_div_iff₀ hw]
    simp [h0 _ this]
  · have h2 : HasDerivAt (fun y => y - a) 1 s := (hasDerivAt_id s).sub_const a
    have h3 : HasDerivAt χ (deriv χ ((s - a) / w)) ((s - a) / w) :=
      (hχ.differentiable (by simp) _).hasDerivAt
    have e : deriv (fun s => χ ((s - a) / w) * (s - a)) s =
        (s - a) / w * deriv χ ((s - a) / w) + χ ((s - a) / w) := by
      refine ((h3.comp s (h2.div_const w)).mul h2).deriv.trans ?_
      simp only [Function.comp_apply]
      ring
    have h4 := hL ((s - a) / w)
    have h5 := h01 ((s - a) / w)
    rw [e]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- The identity of the line is joined to a smooth function that is constant near `e`, through
functions that do not decrease. A small function `h` that increases near `e` makes up for the loss
of speed. -/
theorem exists_pace_tilt {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (e : ℝ) :
    ∃ (l : ℝ × ℝ → ℝ) (h : ℝ → ℝ), ContDiff ℝ ∞ l ∧ ContDiff ℝ ∞ h ∧ (∀ s, l (0, s) = s) ∧
      (∀ᶠ s in 𝓝 e, l (1, s) = e) ∧ (∀ s, w ≤ |s - e| → h s = 0 ∧ ∀ u, l (u, s) = s) ∧
      (∀ s, ∃ q ∈ Icc (0 : ℝ) 1, h s = q * (s - e)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, l (u, s) ∈ uIcc e s ∧ 0 ≤ deriv (fun s => l (u, s)) s ∧
        0 < a * deriv (fun s => l (u, s)) s + u * deriv h s ∧
          (l (u, s) = e → s ≠ e → u * h s ≠ 0) := by
  obtain ⟨L, hL, H⟩ := exists_hump
  obtain ⟨k, hk, hk1, hk0, hkq, hkL⟩ := H e (w / 2) (half_pos hw)
  obtain ⟨j, hj, hj1, hj0, hjq, hjL⟩ := H e (w / 8) (by positivity)
  set c : ℝ := min 1 (a / (L + 1)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hcL : c * L < a := by
    have h1 : c * (L + 1) ≤ a := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    nlinarith
  have hd (u s : ℝ) : deriv (fun s => s - u * j s) s = 1 - u * deriv j s :=
    ((hasDerivAt_id s).sub ((hj.differentiable (by simp) s).hasDerivAt.const_mul u)).deriv
  refine ⟨fun p => p.2 - p.1 * j p.2, fun s => c * k s, contDiff_snd.sub (contDiff_fst.mul
    (hj.comp contDiff_snd)), contDiff_const.mul hk, fun s => by simp, ?_, fun s hs => ?_,
    fun s => ?_, fun u hu s => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds e (show 0 < w / 8 by positivity)] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    simp [hj1 s hs.le]
  · simp [hk0 s (by linarith), hj0 s (by linarith)]
  · obtain ⟨q, hq, h⟩ := hkq s
    exact ⟨c * q, ⟨mul_nonneg hc0.le hq.1, mul_le_one₀ (min_le_left _ _) hq.1 hq.2⟩, by
      simp only [h, mul_assoc]⟩
  · obtain ⟨q, hq, h⟩ := hjq s
    have h1 := hjL s
    have h2 := hkL s
    refine ⟨?_, ?_, ?_, fun h3 h4 => ?_⟩
    · have e1 : s - u * j s = (1 - u * q) • s + (u * q) • e := by
        simp only [h, smul_eq_mul]
        ring
      show s - u * j s ∈ uIcc e s
      rw [e1, uIcc_comm]
      exact (convex_uIcc s e) left_mem_uIcc right_mem_uIcc
        (by nlinarith [hu.1, hu.2, hq.1, hq.2]) (mul_nonneg hu.1 hq.1) (by ring)
    · rw [hd]
      nlinarith [hu.1, hu.2, h1.1, h1.2]
    · rw [hd, deriv_const_mul_field]
      by_cases h3 : |s - e| < w / 2
      · have h4 : deriv k s = 1 := by
          have h5 : k =ᶠ[𝓝 s] fun s => s - e :=
            (((continuous_abs.comp (continuous_sub_right e)).tendsto s).eventually
              (gt_mem_nhds h3)).mono fun y hy => hk1 y (le_of_lt hy)
          rw [h5.deriv_eq, deriv_sub_const, deriv_id'']
        rw [h4]
        have h5 : 0 ≤ a * (u * (1 - deriv j s)) :=
          mul_nonneg ha.le (mul_nonneg hu.1 (by linarith [h1.2]))
        rcases eq_or_lt_of_le hu.1 with h6 | h6
        · rw [← h6]
          simpa using ha
        · nlinarith [mul_pos h6 hc0, hu.2]
      · have h4 : deriv j s = 0 := by
          have h5 : j =ᶠ[𝓝 s] fun _ => 0 :=
            (((continuous_abs.comp (continuous_sub_right e)).tendsto s).eventually
              (lt_mem_nhds (show w / 4 < |s - e| by linarith))).mono fun y hy =>
                hj0 y (by linarith [show w / 4 < |y - e| from hy])
          rw [h5.deriv_eq, deriv_const]
        rw [h4]
        have h5 : -L ≤ u * deriv k s := by nlinarith [hu.1, hu.2, h2.1, h2.2]
        nlinarith
    · have h5 : s - e = u * q * (s - e) := by
        have : s - u * j s = e := h3
        rw [h] at this
        linarith
      have h6 : u * q = 1 := by
        have := sub_ne_zero.2 h4
        field_simp at h5
        linarith
      have h7 : j s ≠ 0 := by
        rw [h]
        exact mul_ne_zero (by rintro rfl; simp at h6) (sub_ne_zero.2 h4)
      have h8 : |s - e| < w / 4 := by
        by_contra h8
        exact h7 (hj0 s (by linarith))
      refine mul_ne_zero (by rintro rfl; simp at h6) (mul_ne_zero hc0.ne' ?_)
      rw [hk1 s (by linarith)]
      exact sub_ne_zero.2 h4

/-- **Independent directions.** For the times `t` in a compact set let `C (t, e)` and `n (t, e)` be
independent vectors of space, where `n (t, e)` is horizontal and `C (t, e)` does not point below the
horizontal plane, if the sign `σ` tells which direction is upwards. Then `C (t, s)`, for parameters
`s` near `e`, stays independent of `n (t, s)` when it is shortened or tilted upwards, and also when
it is tilted downwards by a small angle, and one linear function grows in all these directions. -/
theorem exists_cone {C n : ℝ × ℝ → ℝ × ℝ × ℝ} {e σ : ℝ} (hσ : σ * σ = 1) {T : Set ℝ}
    (hT : IsCompact T) (hC : ∀ t ∈ T, ContinuousAt C (t, e)) (hn : ∀ t ∈ T, ContinuousAt n (t, e))
    (h0 : ∀ t ∈ T, (n (t, e)).2.2 = 0) (hpos : ∀ t ∈ T, 0 ≤ σ * (C (t, e)).2.2)
    (hi : ∀ t ∈ T, LinearIndependent ℝ ![C (t, e), n (t, e)]) :
    ∃ a > 0, ∃ ε > 0, ∀ t ∈ T,
      (∃ f : ℝ × ℝ × ℝ →L[ℝ] ℝ, (∀ β, f (0, 0, β) = σ * β) ∧ ∀ s, |s - e| < ε → a < f (C (t, s))) ∧
      ∀ s, |s - e| < ε → ∀ α β, 0 ≤ α → 0 < a * α + σ * β →
        LinearIndependent ℝ ![α • C (t, s) + (0, 0, β), n (t, s)] := by
  -- a linear function that vanishes on the vector `v`
  set F : ℝ × ℝ × ℝ → ℝ → ℝ × ℝ × ℝ → ℝ := fun v p w =>
    σ * w.2.2 + p * (v.1 * w.2.1 - v.2.1 * w.1) -
      σ * v.2.2 * (v.1 * w.1 + v.2.1 * w.2.1) / (v.1 ^ 2 + v.2.1 ^ 2) with hF
  set p : ℝ → ℝ := fun t => (n (t, e)).1 * (C (t, e)).2.1 - (n (t, e)).2.1 * (C (t, e)).1 with hp
  have hne (t : ℝ) (ht : t ∈ T) : (n (t, e)).1 ^ 2 + (n (t, e)).2.1 ^ 2 ≠ 0 := by
    intro h
    refine (hi t ht).ne_zero 1 (Prod.ext ?_ (Prod.ext ?_ (h0 t ht)))
    · show (n (t, e)).1 = 0
      nlinarith [sq_nonneg (n (t, e)).1, sq_nonneg (n (t, e)).2.1]
    · show (n (t, e)).2.1 = 0
      nlinarith [sq_nonneg (n (t, e)).1, sq_nonneg (n (t, e)).2.1]
  have hQ (t : ℝ) (ht : t ∈ T) : 0 < F (n (t, e)) (p t) (C (t, e)) := by
    have e1 : F (n (t, e)) (p t) (C (t, e)) = σ * (C (t, e)).2.2 + p t ^ 2 := by
      simp only [hF, h0 t ht, hp]
      ring
    rw [e1]
    refine lt_of_le_of_ne (add_nonneg (hpos t ht) (sq_nonneg _)) fun h => ?_
    have h1 : p t = 0 := by nlinarith [hpos t ht, sq_nonneg (p t)]
    have h2 : (C (t, e)).2.2 = 0 := by
      have : σ * (C (t, e)).2.2 = 0 := by nlinarith [hpos t ht, sq_nonneg (p t)]
      exact (mul_eq_zero.1 this).resolve_left fun h => by simp [h] at hσ
    have h3 := LinearIndependent.pair_iff.1 (hi t ht) ((n (t, e)).1 ^ 2 + (n (t, e)).2.1 ^ 2)
      (-((n (t, e)).1 * (C (t, e)).1 + (n (t, e)).2.1 * (C (t, e)).2.1)) ?_
    · exact hne t ht h3.1
    · have h4 : (n (t, e)).1 * (C (t, e)).2.1 = (n (t, e)).2.1 * (C (t, e)).1 := sub_eq_zero.1 h1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        linear_combination -(n (t, e)).2.1 * h4
      · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          Prod.snd_zero, Prod.fst_zero]
        linear_combination (n (t, e)).1 * h4
      · simp [h2, h0 t ht]
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (hT.eventually_forall_of_forall_eventually
    (x₀ := ((0 : ℝ), e, e)) (P := fun z t => z.1 < F (n (t, z.2.1)) (p t) (C (t, z.2.2)) ∧
      (n (t, z.2.1)).1 ^ 2 + (n (t, z.2.1)).2.1 ^ 2 ≠ 0) fun t ht => by
    have hv : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => n (z.2, z.1.2.1)) ((0, e, e), t) :=
      ContinuousAt.comp (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (z.2, z.1.2.1)) (hn t ht) (by fun_prop)
    have hw : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => C (z.2, z.1.2.2)) ((0, e, e), t) :=
      ContinuousAt.comp (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (z.2, z.1.2.2)) (hC t ht) (by fun_prop)
    have hv' : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => n (z.2, e)) ((0, e, e), t) :=
      ContinuousAt.comp (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (z.2, e)) (hn t ht) (by fun_prop)
    have hw' : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => C (z.2, e)) ((0, e, e), t) :=
      ContinuousAt.comp (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (z.2, e)) (hC t ht) (by fun_prop)
    have hd := (hv.fst.pow 2).add (hv.snd.fst.pow 2)
    have hp' := (hv'.fst.mul hw'.snd.fst).sub (hv'.snd.fst.mul hw'.fst)
    have hc := ((continuousAt_const (y := σ)).mul hw.snd.snd).add (hp'.mul
      ((hv.fst.mul hw.snd.fst).sub (hv.snd.fst.mul hw.fst))) |>.sub
        ((((continuousAt_const (y := σ)).mul hv.snd.snd).mul ((hv.fst.mul hw.fst).add
          (hv.snd.fst.mul hw.snd.fst))).div hd (hne t ht))
    exact (continuousAt_fst.fst.eventually_lt hc (hQ t ht)).and (hd.eventually_ne (hne t ht)))
  have hsmall (s s' : ℝ) (h : |s - e| < δ) (h' : |s' - e| < δ) :
      dist ((δ / 2, s, s') : ℝ × ℝ × ℝ) (0, e, e) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_of_pos (half_pos hδ)]
    exact ⟨half_lt_self hδ, h, h'⟩
  refine ⟨δ / 2, half_pos hδ, δ, hδ, fun t ht => ⟨⟨σ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) + p t • ((n (t, e)).1 •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
        (n (t, e)).2.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)), fun β => by simp, fun s hs => ?_⟩,
    fun s hs α β hα hβ => ?_⟩⟩
  · have h1 := (H (hsmall e s (by simpa using hδ) hs) t ht).1
    simpa [hF, h0 t ht] using h1
  · obtain ⟨h1, h2⟩ := H (hsmall s s hs hs) t ht
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    set v := n (t, s) with hv
    set w := C (t, s) with hw
    have e1 : c * (α * w.1) + d * v.1 = 0 := by simpa using congrArg (fun v => v.1) hcd
    have e2 : c * (α * w.2.1) + d * v.2.1 = 0 := by simpa using congrArg (fun v => v.2.1) hcd
    have e3 : c * (α * w.2.2 + β) + d * v.2.2 = 0 := by
      simpa [mul_add] using congrArg (fun v => v.2.2) hcd
    have hq : σ * v.2.2 / (v.1 ^ 2 + v.2.1 ^ 2) * (v.1 ^ 2 + v.2.1 ^ 2) = σ * v.2.2 :=
      div_mul_cancel₀ _ h2
    have e4 : c * (α * F v (p t) w + σ * β) = 0 := by
      simp only [hF]
      rw [mul_div_right_comm]
      linear_combination σ * e3 + p t * (v.1 * e2 - v.2.1 * e1) -
        σ * v.2.2 / (v.1 ^ 2 + v.2.1 ^ 2) * (v.1 * e1 + v.2.1 * e2) + d * hq
    have hc : c = 0 := (mul_eq_zero.1 e4).resolve_right (ne_of_gt (by nlinarith))
    refine ⟨hc, ?_⟩
    rw [hc, zero_mul, zero_add] at e1 e2
    by_contra hd
    rw [(mul_eq_zero.1 e1).resolve_left hd, (mul_eq_zero.1 e2).resolve_left hd] at h2
    simp at h2

end FurtherNotions.SurfaceEmbedding

end
