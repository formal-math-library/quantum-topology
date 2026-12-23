/-
The curves parallel to the core of an unknotted twisted annulus.
-/
import Canon.Lemmas.Knot.PushoffLinkingNumber

/-!
# Parallel curves of a twisted band

A band of segments orthogonal to the unit circle of the plane, which turns `k` times about the
circle, is the union of curves parallel to the circle.

## Main definitions and results

* `Published3.bandCurve k s`: the parallel curve at the signed distance `s` from the circle;
* `Published3.bandCurve_injective`: the parallel curves are simple and disjoint;
* `Published3.linkingIntegral_bandCurve`: any two of them have linking number `k`.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Published3

/-- The point at the signed distance `s` from the point `(cos t, sin t, 0)` of the unit circle, on
the line orthogonal to the circle that turns `k` times about the circle while `t` runs once around:
it has the direction `cos (k t) (cos t, sin t, 0) - sin (k t) (0, 0, 1)`. -/
def bandCurve (k : ℤ) (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + s * Real.cos (k * t)) * Real.cos t, (1 + s * Real.cos (k * t)) * Real.sin t,
    -(s * Real.sin (k * t))]

/-- The parallel curves depend smoothly on their parameter and on the distance. -/
theorem contDiff_bandCurve (k : ℤ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => bandCurve k p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 + p.1 * Real.cos (k * p.2)) * Real.cos p.2
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 + p.1 * Real.cos (k * p.2)) * Real.sin p.2
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => -(p.1 * Real.sin (k * p.2))
    fun_prop

/-- The parallel curves are closed. -/
theorem periodic_bandCurve (k : ℤ) (s : ℝ) :
    Function.Periodic (bandCurve k s) (2 * Real.pi) := fun t => by
  simp [bandCurve, mul_add, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The velocity of a parallel curve. -/
theorem hasDerivAt_bandCurve (k : ℤ) (s t : ℝ) :
    HasDerivAt (bandCurve k s)
      !₂[-(s * (Real.sin (k * t) * k)) * Real.cos t + (1 + s * Real.cos (k * t)) * -Real.sin t,
        -(s * (Real.sin (k * t) * k)) * Real.sin t + (1 + s * Real.cos (k * t)) * Real.cos t,
        -(s * (Real.cos (k * t) * k))] t := by
  have hk : HasDerivAt (fun t : ℝ => (k : ℝ) * t) k t := by
    simpa using (hasDerivAt_id t).const_mul (k : ℝ)
  have hr : HasDerivAt (fun t : ℝ => 1 + s * Real.cos (k * t))
      (-(s * (Real.sin (k * t) * k))) t := by
    simpa using (hk.cos.const_mul s).const_add 1
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hr.mul (Real.hasDerivAt_cos t)
  · exact hr.mul (Real.hasDerivAt_sin t)
  · exact (hk.sin.const_mul s).neg

/-- Near the circle the parallel curves stay away from the axis. -/
theorem one_add_mul_cos_pos {s : ℝ} (hs : |s| ≤ 1 / 2) (x : ℝ) : 0 < 1 + s * Real.cos x := by
  have h1 : |s * Real.cos x| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg s) (Real.abs_cos_le_one x)).trans hs
  linarith [neg_le_of_abs_le h1]

/-- The velocity of a parallel curve vanishes nowhere. -/
theorem deriv_bandCurve_ne_zero (k : ℤ) {s : ℝ} (hs : |s| ≤ 1 / 2) (t : ℝ) :
    deriv (bandCurve k s) t ≠ 0 := by
  rw [(hasDerivAt_bandCurve k s t).deriv]
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp at h0 h1
  refine (one_add_mul_cos_pos hs (k * t)).ne' ?_
  linear_combination -Real.sin t * h0 + Real.cos t * h1 -
    (1 + s * Real.cos (k * t)) * Real.sin_sq_add_cos_sq t

/-- The parallel curves are simple, and curves at different distances are disjoint. -/
theorem bandCurve_injective (k : ℤ) {s s' t t' : ℝ} (hs : |s| ≤ 1 / 2) (hs' : |s'| ≤ 1 / 2)
    (h : bandCurve k s t = bandCurve k s' t') : s = s' ∧ ∃ m : ℤ, t - t' = m * (2 * Real.pi) := by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [bandCurve] at h0 h1 h2
  have hr := one_add_mul_cos_pos hs (k * t)
  have hr' := one_add_mul_cos_pos hs' (k * t')
  have e : 1 + s * Real.cos (k * t) = 1 + s' * Real.cos (k * t') := by
    refine (sq_eq_sq₀ hr.le hr'.le).1 ?_
    linear_combination
      ((1 + s * Real.cos (k * t)) * Real.cos t + (1 + s' * Real.cos (k * t')) * Real.cos t') * h0 +
      ((1 + s * Real.cos (k * t)) * Real.sin t + (1 + s' * Real.cos (k * t')) * Real.sin t') * h1 -
      (1 + s * Real.cos (k * t)) ^ 2 * Real.sin_sq_add_cos_sq t +
      (1 + s' * Real.cos (k * t')) ^ 2 * Real.sin_sq_add_cos_sq t'
  rw [← e] at h0 h1
  obtain ⟨m, hm⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr.ne' h0)
    (mul_left_cancel₀ hr.ne' h1)
  refine ⟨?_, m, hm⟩
  have hk : (k : ℝ) * t = k * t' + (k * m : ℤ) * (2 * Real.pi) := by
    push_cast
    linear_combination (k : ℝ) * hm
  rw [hk, Real.cos_add_int_mul_two_pi] at e
  rw [hk, Real.sin_add_int_mul_two_pi] at h2
  linear_combination Real.cos (k * t') * e + Real.sin (k * t') * h2 -
    (s - s') * Real.sin_sq_add_cos_sq (k * t')

/-- The Gauss linking integral of two parallel curves of a band that turns `k` times is `4πk`. -/
theorem linkingIntegral_bandCurve (k : ℤ) {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (hab : a ≠ b) :
    Knot.linkingIntegral (bandCurve k a) (bandCurve k b) = 4 * Real.pi * k := by
  have hC : ∀ s, ContDiff ℝ 1 (bandCurve k s) := fun s =>
    ((contDiff_bandCurve k).comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  wlog h : a < b generalizing a b
  · rw [Knot.linkingIntegral_symm (hC a) (hC b)
      fun s t e => hab (bandCurve_injective k ha hb e).1]
    exact this hb ha hab.symm (hab.symm.lt_of_le (not_lt.1 h))
  obtain ⟨K, hK, hv⟩ := Knot.FramedLink.exists_unknot_twisted (-k)
  obtain ⟨ε₀, hε₀, hε⟩ :=
    Knot.FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot (-k) hK hv
  set δ : ℝ := min ε₀ (1 / 2)
  have hδ : 0 < δ := lt_min hε₀ (by norm_num)
  have hδ' : δ ≤ 1 / 2 := min_le_right _ _
  have key := hε δ hδ (min_le_left _ _)
  have h0 : K.toFun 0 = bandCurve k 0 := by
    funext t
    rw [show K.toFun 0 = Knot.unknot 0 by rw [hK]]
    ext j
    fin_cases j <;> simp [Knot.unknot, Knot.Link.ofContDiff, Knot.unknotCurve, bandCurve]
  have h1 : (K.pushoff 0 δ : ℝ → EuclideanSpace ℝ (Fin 3)) = bandCurve k δ := by
    funext t
    show K.toFun 0 t + δ • K.framing 0 t = _
    rw [hv, h0]
    ext j
    fin_cases j <;> simp [bandCurve] <;> ring
  rw [h0, h1, neg_neg] at key
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hB : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 fun p => bandCurve k (f p) p.2 :=
    fun hf => ((contDiff_bandCurve k).of_le ENat.LEInfty.out).comp (hf.prodMk contDiff_snd)
  have e := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u => bandCurve k ((1 - Real.smoothTransition u) * a))
    (g₂ := fun u => bandCurve k ((1 - Real.smoothTransition u) * b + Real.smoothTransition u * δ))
    (hB ((contDiff_const.sub hσ).mul contDiff_const))
    (hB (((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const)))
    (fun _ => periodic_bandCurve k _) (fun _ => periodic_bandCurve k _)
    (fun u s t e => by
      have u0 := Real.smoothTransition.nonneg u
      have u1 := Real.smoothTransition.le_one u
      have ha' := abs_le.1 ha
      have hb' := abs_le.1 hb
      have := (bandCurve_injective k (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
        (abs_le.2 ⟨by nlinarith, by nlinarith⟩) e).1
      rcases u1.lt_or_eq with u2 | u2
      · nlinarith [mul_nonneg u0 hδ.le]
      · rw [u2] at this
        linarith) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul, zero_mul,
    add_zero, sub_self, zero_add] at e
  rw [e, key]

end Published3
