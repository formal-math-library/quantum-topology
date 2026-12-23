/-
The flying saucer and pairs of its moved copies, as links in space.
-/
import Canon.Diagram.Plane
import Canon.Knot.Basic
import Canon.Lemmas.Analysis.EuclideanDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The flying saucer

The curve `(cos t, -3 sin t cos t, sin³ t)`, its tilted and moved copies, and the links formed
by one or two of them, with the double points and turning points of their projections to the
`(x, z)`-plane.
-/

namespace Knot.Link.FlyingSaucer

open scoped Manifold ContDiff
open Real Set

noncomputable section

/-- The flying saucer, tilted by `a` and moved by `(b, a, c)`. -/
def curve (a b c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos t + b, -3 * (sin t * cos t) + a, sin t ^ 3 + a * (cos t + b) + c]

/-- The moved saucer is smooth. -/
theorem contDiff_curve (a b c : ℝ) : ContDiff ℝ ∞ (curve a b c) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k <;> simp only [curve] <;> simp <;> fun_prop

/-- The coordinates of the velocity. -/
theorem deriv_curve (a b c t : ℝ) :
    deriv (curve a b c) t 0 = -sin t ∧
      deriv (curve a b c) t 1 = -3 * (cos t * cos t - sin t * sin t) ∧
      deriv (curve a b c) t 2 = 3 * sin t ^ 2 * cos t - a * sin t := by
  have hd : DifferentiableAt ℝ (curve a b c) t :=
    (contDiff_curve a b c).differentiable (by simp) t
  refine ⟨?_, ?_, ?_⟩ <;> rw [deriv_euclidean_apply hd]
  · change deriv (fun u => cos u + b) t = _
    simp
  · change deriv (fun u => -3 * (sin u * cos u) + a) t = _
    have h := (((hasDerivAt_sin t).mul (hasDerivAt_cos t)).const_mul (-3)).add_const a
    exact h.deriv.trans (by ring)
  · change deriv (fun u => sin u ^ 3 + a * (cos u + b) + c) t = _
    have h := (((hasDerivAt_sin t).pow 3).add
      (((hasDerivAt_cos t).add_const b).const_mul a)).add_const c
    exact h.deriv.trans (by push_cast; ring)

/-- The moved saucer closes up. -/
theorem periodic_curve (a b c : ℝ) : Function.Periodic (curve a b c) (2 * π) := fun t => by
  simp [curve, sin_add_two_pi, cos_add_two_pi]

/-- The moved saucer is immersed. -/
theorem deriv_curve_ne_zero (a b c t : ℝ) : deriv (curve a b c) t ≠ 0 := fun h => by
  obtain ⟨h0, h1, -⟩ := deriv_curve a b c t
  rw [h] at h0 h1
  simp only [PiLp.zero_apply] at h0 h1
  nlinarith [sin_sq_add_cos_sq t]

/-- Equal sines and cosines give the same point of the circle. -/
theorem angle_eq {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, hk.trans (mul_comm _ _)⟩

/-- The saucer passes no point twice, not even its front. -/
theorem angle_eq_of_front {a b c s t : ℝ} (h0 : curve a b c s 0 = curve a b c t 0)
    (h2 : curve a b c s 2 = curve a b c t 2) : ∃ k : ℤ, s - t = k * (2 * π) := by
  simp only [curve] at h0 h2
  simp at h0 h2
  have hc : cos s = cos t := by linarith
  rw [hc] at h2
  refine angle_eq hc ?_
  have h3 : sin s ^ 3 = sin t ^ 3 := by linarith
  exact (Odd.strictMono_pow (R := ℝ) ⟨1, by norm_num⟩).injective h3

/-- The flying saucer as a link. -/
def saucer : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => curve 0 0 0) (fun _ => contDiff_curve _ _ _)
    (fun _ => periodic_curve _ _ _) (fun _ t => deriv_curve_ne_zero _ _ _ t)
    fun i j _ _ h => ⟨Subsingleton.elim i j, angle_eq_of_front (congrArg (· 0) h) (congrArg (· 2) h)⟩

/-- Two moved saucers that miss each other. -/
def pairOf (a b c : ℝ) (h : ∀ s t, curve 0 0 0 s ≠ curve a b c t) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff ![curve 0 0 0, curve a b c]
    (fun i => by fin_cases i <;> exact contDiff_curve _ _ _)
    (fun i => by fin_cases i <;> exact periodic_curve _ _ _)
    (fun i t => by fin_cases i <;> exact deriv_curve_ne_zero _ _ _ t)
    (fun i j s t hst => by
      fin_cases i <;> fin_cases j <;> simp at hst
      · exact ⟨rfl, angle_eq_of_front (congrArg (· 0) hst) (congrArg (· 2) hst)⟩
      · exact absurd hst (h s t)
      · exact absurd hst.symm (h t s)
      · exact ⟨rfl, angle_eq_of_front (congrArg (· 0) hst) (congrArg (· 2) hst)⟩)

/-- The saucer misses its copy lifted by `1/4`. -/
theorem curve_ne_lift (s t : ℝ) : curve 0 0 0 s ≠ curve 0 0 (1 / 4) t := fun h => by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp [curve] at h0 h1 h2
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have e : sin s ^ 2 = sin t ^ 2 := by rw [h0] at hs; linarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e' | e'
  · rw [e'] at h2; linarith
  · rw [e', h0] at h1
    rw [e'] at h2
    have hz : sin t * cos t = 0 := by linarith
    rcases mul_eq_zero.1 hz with h' | h'
    · rw [h'] at h2; norm_num at h2
    · have : sin t ^ 2 = 1 := by rw [h'] at ht; linarith
      rcases sq_eq_one_iff.1 this with h'' | h'' <;> rw [h''] at h2 <;> norm_num at h2

/-- The saucer and its copy lifted by `1/4`. -/
def lifted : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 := pairOf 0 0 (1 / 4) curve_ne_lift

/-- The velocity in `x` of the saucers. -/
theorem deriv_lifted_zero (i : Fin 2) (t : ℝ) : deriv (lifted i) t 0 = -sin t := by
  fin_cases i <;> exact (deriv_curve _ _ _ t).1

/-- The parameters of one period at which the sine vanishes. -/
theorem sin_eq_zero_iff_mem {t : ℝ} (ht : t ∈ Ico 0 (2 * π)) : sin t = 0 ↔ t = 0 ∨ t = π := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
  obtain ⟨k, rfl⟩ := sin_eq_zero_iff.1 h
  have h1 : (k : ℝ) < 2 := by nlinarith [pi_pos, ht.2]
  have h2 : (0 : ℝ) ≤ k := by nlinarith [pi_pos, ht.1]
  have h1' : k < 2 := by exact_mod_cast h1
  have h2' : 0 ≤ k := by exact_mod_cast h2
  interval_cases k <;> simp

/-- Two saucers, one lifted by `1/4`, meet in the front only at two heights. -/
theorem front_lift {s t : ℝ} (h0 : curve 0 0 0 s 0 = curve 0 0 (1 / 4) t 0)
    (h2 : curve 0 0 0 s 2 = curve 0 0 (1 / 4) t 2) :
    cos s = cos t ∧ sin s = 1 / 2 ∧ sin t = -(1 / 2) := by
  simp [curve] at h0 h2
  have e : sin s ^ 2 = sin t ^ 2 := by
    have hs := sin_sq_add_cos_sq s
    have ht := sin_sq_add_cos_sq t
    rw [h0] at hs
    linarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e' | e'
  · rw [e'] at h2; linarith
  · have h3 : sin s ^ 3 = (1 / 2) ^ 3 := by
      rw [show sin t = -sin s by linarith] at h2
      linarith [show (-sin s) ^ 3 = -(sin s ^ 3) by ring]
    have h4 := (Odd.strictMono_pow (R := ℝ) ⟨1, by norm_num⟩).injective h3
    exact ⟨h0, h4, by linarith⟩

/-- A parameter of one period is found from its cosine and sine. -/
theorem eq_of_cos_sin {s t : ℝ} (hs : s ∈ Ico 0 (2 * π)) (ht : t ∈ Ico 0 (2 * π))
    (hc : cos s = cos t) (hn : sin s = sin t) : s = t := by
  obtain ⟨k, hk⟩ := angle_eq hc hn
  have h1 : (k : ℝ) < 1 := by nlinarith [pi_pos, hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by nlinarith [pi_pos, hs.1, ht.2]
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simp at hk
  linarith

/-- The sines and cosines of the four parameters of the crossings. -/
theorem crossing_values :
    sin (11 * π / 6) = -(1 / 2) ∧ cos (11 * π / 6) = √3 / 2 ∧
      sin (7 * π / 6) = -(1 / 2) ∧ cos (7 * π / 6) = -(√3 / 2) ∧
      sin (5 * π / 6) = 1 / 2 ∧ cos (5 * π / 6) = -(√3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 11 * π / 6 = 2 * π - π / 6 by ring, sin_two_pi_sub, sin_pi_div_six]
  · rw [show 11 * π / 6 = 2 * π - π / 6 by ring, cos_two_pi_sub, cos_pi_div_six]
  · rw [show 7 * π / 6 = π / 6 + π by ring, sin_add_pi, sin_pi_div_six]
  · rw [show 7 * π / 6 = π / 6 + π by ring, cos_add_pi, cos_pi_div_six]
  · rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]
  · rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]

/-- The saucer misses its copy moved by `(-2, 0, -1)`. -/
theorem curve_ne_stack (s t : ℝ) : curve 0 0 0 s ≠ curve 0 (-2) (-1) t := fun h => by
  have h0 := congrArg (· 0) h
  have h2 := congrArg (· 2) h
  simp [curve] at h0 h2
  have hs : cos s = -1 := by linarith [cos_le_one t, neg_one_le_cos s]
  have ht : cos t = 1 := by linarith
  have hs' : sin s = 0 := by nlinarith [sin_sq_add_cos_sq s]
  have ht' : sin t = 0 := by nlinarith [sin_sq_add_cos_sq t]
  rw [hs', ht'] at h2
  norm_num at h2

/-- The saucer misses its copy tilted by `10`. -/
theorem curve_ne_tilt (s t : ℝ) : curve 0 0 0 s ≠ curve 10 1 1 t := fun h => by
  have h1 := congrArg (· 1) h
  simp [curve] at h1
  nlinarith [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t, sq_nonneg (sin s - cos s),
    sq_nonneg (sin s + cos s), sq_nonneg (sin t - cos t), sq_nonneg (sin t + cos t)]

/-- The front of the saucer has no double point. -/
theorem crossingSet_saucer : {q : (Fin 1 × ℝ) × (Fin 1 × ℝ) | q.1.2 ∈ Ico 0 (2 * π) ∧
    q.2.2 ∈ Ico 0 (2 * π) ∧ saucer q.1.1 q.1.2 0 = saucer q.2.1 q.2.2 0 ∧
    saucer q.1.1 q.1.2 2 = saucer q.2.1 q.2.2 2 ∧
    saucer q.1.1 q.1.2 1 < saucer q.2.1 q.2.2 1} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun ⟨⟨i, s⟩, ⟨j, t⟩⟩ ⟨_, _, h0, h2, h1⟩ => ?_
  change curve 0 0 0 s 1 < curve 0 0 0 t 1 at h1
  obtain ⟨k, hk⟩ := angle_eq_of_front (a := 0) (b := 0) (c := 0) h0 h2
  have e : curve 0 0 0 s = curve 0 0 0 t := by
    rw [show s = t + k * (2 * π) by linarith]
    exact (periodic_curve 0 0 0).int_mul k t
  rw [e] at h1
  exact lt_irrefl _ h1

/-- The double points of the front of the lifted pair, the branch with the smaller `y` first. -/
theorem crossingSet_lifted : {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | q.1.2 ∈ Ico 0 (2 * π) ∧
    q.2.2 ∈ Ico 0 (2 * π) ∧ lifted q.1.1 q.1.2 0 = lifted q.2.1 q.2.2 0 ∧
    lifted q.1.1 q.1.2 2 = lifted q.2.1 q.2.2 2 ∧ lifted q.1.1 q.1.2 1 < lifted q.2.1 q.2.2 1} =
    {(((0 : Fin 2), π / 6), ((1 : Fin 2), 11 * π / 6)),
      (((1 : Fin 2), 7 * π / 6), ((0 : Fin 2), 5 * π / 6))} := by
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := crossing_values
  have v7 := sin_pi_div_six
  have v8 := cos_pi_div_six
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hI : ∀ r : ℝ, 0 ≤ r → r < 2 → r * π ∈ Ico 0 (2 * π) := fun r h h' =>
    ⟨mul_nonneg h pi_pos.le, mul_lt_mul_of_pos_right h' pi_pos⟩
  have m1 : π / 6 ∈ Ico 0 (2 * π) := by
    have := hI (1 / 6) (by norm_num) (by norm_num); rwa [one_div_mul_eq_div] at this
  have m2 : 11 * π / 6 ∈ Ico 0 (2 * π) := ⟨by positivity, by linarith [pi_pos]⟩
  have m3 : 7 * π / 6 ∈ Ico 0 (2 * π) := ⟨by positivity, by linarith [pi_pos]⟩
  have m4 : 5 * π / 6 ∈ Ico 0 (2 * π) := ⟨by positivity, by linarith [pi_pos]⟩
  have habs : ∀ {c : ℝ}, c ^ 2 = 3 / 4 → c = √3 / 2 ∨ c = -(√3 / 2) := fun {c} h =>
    eq_or_eq_neg_of_sq_eq_sq c (√3 / 2)
      (by rw [h, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)
  ext ⟨⟨i, s⟩, ⟨j, t⟩⟩
  constructor
  · rintro ⟨hs, ht, h0, h2, h1⟩
    fin_cases i <;> fin_cases j <;>
      simp only [lifted, pairOf, Link.ofContDiff_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    · obtain ⟨k, hk⟩ := angle_eq_of_front h0 h2
      rw [show s = t + k * (2 * π) by linarith, (periodic_curve 0 0 0).int_mul k t] at h1
      exact absurd h1 (lt_irrefl _)
    · obtain ⟨hc, hss, hst⟩ := front_lift h0 h2
      simp [curve, hss, hst, hc] at h1
      have hc3 : cos t = √3 / 2 := by
        rcases habs (c := cos t) (by have := sin_sq_add_cos_sq t; rw [hst] at this; linarith)
          with h | h
        · exact h
        · rw [h] at h1; linarith
      left
      simp only [Prod.mk.injEq, Fin.zero_eta, Fin.mk_one, true_and]
      exact ⟨eq_of_cos_sin hs m1 (by rw [hc, hc3, v8]) (by rw [hss, v7]),
        eq_of_cos_sin ht m2 (by rw [hc3, v2]) (by rw [hst, v1])⟩
    · obtain ⟨hc, hst, hss⟩ := front_lift h0.symm h2.symm
      simp [curve, hss, hst, hc] at h1
      have hc3 : cos s = -(√3 / 2) := by
        rcases habs (c := cos s) (by have := sin_sq_add_cos_sq s; rw [hss] at this; linarith)
          with h | h
        · rw [h] at h1; linarith
        · exact h
      right
      simp only [Set.mem_singleton_iff, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one, true_and]
      exact ⟨eq_of_cos_sin hs m3 (by rw [hc3, v4]) (by rw [hss, v3]),
        eq_of_cos_sin ht m4 (by rw [hc, hc3, v6]) (by rw [hst, v5])⟩
    · obtain ⟨k, hk⟩ := angle_eq_of_front h0 h2
      rw [show s = t + k * (2 * π) by linarith, (periodic_curve 0 0 _).int_mul k t] at h1
      exact absurd h1 (lt_irrefl _)
  · rintro (h | h)
    · obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using h
      exact ⟨m1, m2, by norm_num [lifted, pairOf, curve, v2, v8],
        by norm_num [lifted, pairOf, curve, v1, v7]; rfl,
        by norm_num [lifted, pairOf, curve, v1, v2, v7, v8]⟩
    · obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := by simpa only [Prod.mk.injEq, mem_singleton_iff] using h
      exact ⟨m3, m4, by norm_num [lifted, pairOf, curve, v4, v6],
        by norm_num [lifted, pairOf, curve, v3, v5]; rfl,
        by norm_num [lifted, pairOf, curve, v3, v4, v5, v6]⟩

/-- The parameters of one period at which the saucer turns back in `x`. -/
theorem cuspSet_saucer : {p : Fin 1 × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (saucer p.1) p.2 0 = 0} =
    {((0 : Fin 1), (0 : ℝ)), ((0 : Fin 1), π)} := by
  ext ⟨i, t⟩
  fin_cases i
  have h0 : deriv (saucer 0) t 0 = -sin t := (deriv_curve 0 0 0 t).1
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, Fin.zero_eta,
    true_and, h0, neg_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ => (sin_eq_zero_iff_mem h1).1 h2, fun h' => ?_⟩
  have : t ∈ Ico 0 (2 * π) := by
    rcases h' with rfl | rfl <;> exact ⟨by positivity, by linarith [pi_pos]⟩
  exact ⟨this, (sin_eq_zero_iff_mem this).2 h'⟩

end

end Knot.Link.FlyingSaucer
