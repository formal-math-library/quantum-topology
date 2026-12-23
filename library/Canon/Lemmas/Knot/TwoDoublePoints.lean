/-
Two singular knots with two double points each: in the first the double points are met in the
order 1122 along the curve, in the second in the order 1212.
-/
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Vassiliev.FigureEightCurve

/-!
# Two singular knots with two double points

Two closed curves in `ℝ³`, each with exactly two transversal double points, that differ in the
order in which the double points are met along the curve.

* `Knot.parallelPairCurve t = (cos t + sin t, (sin t - cos t) sin 2t, 0)` is a plane curve with
  three lobes in a row.  It passes through `(1, 0, 0)` at the parameters `0` and `π/2` and through
  `(-1, 0, 0)` at `π` and `3π/2`: going once around, the double points are met in the order
  1, 1, 2, 2.
* `Knot.crossedPairCurve t = ((2 + sin 2t cos t) cos 2t, (2 + sin 2t cos t) sin 2t, sin 2t sin t)`
  runs twice around the vertical axis.  It passes through `(2, 0, 0)` at the parameters `0` and
  `π` and through `(-2, 0, 0)` at `π/2` and `3π/2`: the double points are met in the order
  1, 2, 1, 2.

For both curves the file proves smoothness, the velocity, the exact list of coincidences and the
velocities at the double points, and packages them as singular knots `Knot.parallelPairKnot` and
`Knot.crossedPairKnot` with two numbered double points.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### Quarter turns -/

/-- The sine of `3π/2`. -/
theorem sin_three_quarters_turn : Real.sin (3 * Real.pi / 2) = -1 := by
  have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_two]

/-- The cosine of `3π/2`. -/
theorem cos_three_quarters_turn : Real.cos (3 * Real.pi / 2) = 0 := by
  have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- The sine of `2t` vanishes exactly when `t` is one of `0`, `π/2`, `π`, `3π/2` modulo `2π`. -/
theorem sin_two_mul_eq_zero_iff {t : ℝ} :
    Real.sin (2 * t) = 0 ↔
      (∃ m : ℤ, t - 0 = m * (2 * Real.pi)) ∨ (∃ m : ℤ, t - Real.pi / 2 = m * (2 * Real.pi)) ∨
        (∃ m : ℤ, t - Real.pi = m * (2 * Real.pi)) ∨
          ∃ m : ℤ, t - 3 * Real.pi / 2 = m * (2 * Real.pi) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    have h4 := Int.emod_add_mul_ediv n 4
    have h0 := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
    have hn' : (n : ℝ) = ((n % 4 : ℤ) : ℝ) + 4 * ((n / 4 : ℤ) : ℝ) := by exact_mod_cast h4.symm
    have ht : t = ((n % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((n / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
      have : t = (n : ℝ) * (Real.pi / 2) := by linarith
      rw [this, hn']
      ring
    generalize n % 4 = r at h0 h1 ht
    interval_cases r
    · exact Or.inl ⟨n / 4, by rw [ht]; push_cast; ring⟩
    · exact Or.inr (Or.inl ⟨n / 4, by rw [ht]; push_cast; ring⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n / 4, by rw [ht]; push_cast; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n / 4, by rw [ht]; push_cast; ring⟩))
  · have key : ∀ (c : ℝ), Real.sin (2 * c) = 0 → ∀ m : ℤ, t - c = m * (2 * Real.pi) →
        Real.sin (2 * t) = 0 := by
      intro c hc m hm
      have e : 2 * t = 2 * c + (2 * m : ℤ) * (2 * Real.pi) := by
        push_cast
        linarith
      rw [e, Real.sin_add_int_mul_two_pi, hc]
    rintro (⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩)
    · exact key 0 (by simp) m hm
    · exact key (Real.pi / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]) m hm
    · exact key Real.pi Real.sin_two_pi m hm
    · refine key (3 * Real.pi / 2) ?_ m hm
      rw [Real.sin_two_mul, cos_three_quarters_turn, mul_zero]

/-! ### Two double points in the order 1122 -/

/-- The plane curve `t ↦ (cos t + sin t, (sin t - cos t) sin 2t, 0)`: three lobes in a row, the
middle one joined to the outer ones at the points `(1, 0, 0)` and `(-1, 0, 0)`. -/
def parallelPairCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t + Real.sin t, (Real.sin t - Real.cos t) * Real.sin (2 * t), 0]

/-- The first coordinate of `parallelPairCurve t` is `cos t + sin t`. -/
theorem parallelPairCurve_apply_zero (t : ℝ) :
    parallelPairCurve t 0 = Real.cos t + Real.sin t := rfl

/-- The second coordinate of `parallelPairCurve t` is `(sin t - cos t) * sin (2 * t)`. -/
theorem parallelPairCurve_apply_one (t : ℝ) :
    parallelPairCurve t 1 = (Real.sin t - Real.cos t) * Real.sin (2 * t) := rfl

/-- The third coordinate of `parallelPairCurve t` is `0`. -/
theorem parallelPairCurve_apply_two (t : ℝ) : parallelPairCurve t 2 = 0 := rfl

/-- The curve with two double points in the order 1122 is smooth. -/
theorem contDiff_parallelPairCurve : ContDiff ℝ ∞ parallelPairCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.add Real.contDiff_sin
  · exact (Real.contDiff_sin.sub Real.contDiff_cos).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const

/-- The curve with two double points in the order 1122 has period `2π`. -/
theorem periodic_parallelPairCurve : Function.Periodic parallelPairCurve (2 * Real.pi) := by
  intro t
  have h : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  simp only [parallelPairCurve, Real.cos_add_two_pi, Real.sin_add_two_pi, h]

/-- The velocity of the curve with two double points in the order 1122. -/
theorem hasDerivAt_parallelPairCurve (t : ℝ) :
    HasDerivAt parallelPairCurve
      (!₂[Real.cos t - Real.sin t,
          (Real.cos t + Real.sin t) * Real.sin (2 * t) +
            (Real.sin t - Real.cos t) * (2 * Real.cos (2 * t)), 0] :
        EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h := (Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)
    have e : -Real.sin t + Real.cos t = Real.cos t - Real.sin t := by ring
    rw [e] at h
    exact h
  · have h : HasDerivAt (fun s => (Real.sin s - Real.cos s) * Real.sin (2 * s))
        ((Real.cos t - -Real.sin t) * Real.sin (2 * t) +
          (Real.sin t - Real.cos t) * (2 * Real.cos (2 * t))) t :=
      ((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).mul (hasDerivAt_sin_mul 2 t)
    have e : (Real.cos t - -Real.sin t) * Real.sin (2 * t) +
        (Real.sin t - Real.cos t) * (2 * Real.cos (2 * t)) =
          (Real.cos t + Real.sin t) * Real.sin (2 * t) +
            (Real.sin t - Real.cos t) * (2 * Real.cos (2 * t)) := by ring
    rw [e] at h
    exact h
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of the curve `parallelPairCurve` at the parameter `t`. -/
theorem deriv_parallelPairCurve (t : ℝ) :
    deriv parallelPairCurve t =
      !₂[Real.cos t - Real.sin t,
          (Real.cos t + Real.sin t) * Real.sin (2 * t) +
            (Real.sin t - Real.cos t) * (2 * Real.cos (2 * t)), 0] :=
  (hasDerivAt_parallelPairCurve t).deriv

/-- The velocity of the curve with two double points in the order 1122 vanishes nowhere. -/
theorem deriv_parallelPairCurve_ne_zero (t : ℝ) : deriv parallelPairCurve t ≠ 0 := by
  rw [deriv_parallelPairCurve]
  intro h
  have h0 : Real.cos t - Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (Real.cos t + Real.sin t) * Real.sin (2 * t) +
      (Real.sin t - Real.cos t) * (2 * Real.cos (2 * t)) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have hs : Real.sin t = Real.cos t := by linarith
  have h2 := Real.sin_sq_add_cos_sq t
  rw [Real.sin_two_mul, hs] at h1
  rw [hs] at h2
  have h3 : Real.cos t ^ 2 = 1 / 2 := by linarith
  have h4 : 4 * Real.cos t * Real.cos t ^ 2 = 0 := by linarith
  rw [h3] at h4
  have h5 : Real.cos t = 0 := by linarith
  rw [h5] at h3
  norm_num at h3

/-- **Coincidences of the curve with two double points in the order 1122.**  Two parameters `s`
and `t` have the same image exactly when they differ by a multiple of `2π`, or `t` is one of
`0`, `π/2`, `π`, `3π/2` modulo `2π` and `s` is `π/2 - t` modulo `2π`. -/
theorem parallelPairCurve_eq_iff {s t : ℝ} :
    parallelPairCurve s = parallelPairCurve t ↔
      (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        (Real.sin (2 * t) = 0 ∧ ∃ k : ℤ, s - (Real.pi / 2 - t) = k * (2 * Real.pi)) := by
  constructor
  · intro h
    rw [Vassiliev.euclidean3_eq_iff] at h
    obtain ⟨h0, h1, -⟩ := h
    simp only [parallelPairCurve_apply_zero, parallelPairCurve_apply_one] at h0 h1
    have hc : Real.cos (s - Real.pi / 4) = Real.cos (t - Real.pi / 4) := by
      rw [Real.cos_sub, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination (Real.sqrt 2 / 2) * h0
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hc
    · exact Or.inl ⟨-k, by push_cast; linarith⟩
    · have es : s = Real.pi / 2 - t + (k : ℤ) * (2 * Real.pi) := by linarith
      have es2 : 2 * s = Real.pi - 2 * t + (2 * k : ℤ) * (2 * Real.pi) := by
        rw [es]
        push_cast
        ring
      have hsin : Real.sin s = Real.cos t := by
        rw [es, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two_sub]
      have hcos : Real.cos s = Real.sin t := by
        rw [es, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two_sub]
      have hsin2 : Real.sin (2 * s) = Real.sin (2 * t) := by
        rw [es2, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
      rw [hsin, hcos, hsin2] at h1
      have h2 : (Real.sin t - Real.cos t) * Real.sin (2 * t) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : Real.sin (t - Real.pi / 4) = 0 := by
          rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
          linear_combination (Real.sqrt 2 / 2) * h3
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h4
        exact Or.inl ⟨k - n, by push_cast; linarith⟩
      · exact Or.inr ⟨h3, k, by linarith⟩
  · rintro (h | ⟨h2, h⟩)
    · exact eq_of_periodic_of_sub_eq_int_mul periodic_parallelPairCurve h
    · rw [eq_of_periodic_of_sub_eq_int_mul periodic_parallelPairCurve h, Vassiliev.euclidean3_eq_iff]
      have e : 2 * (Real.pi / 2 - t) = Real.pi - 2 * t := by ring
      simp only [parallelPairCurve_apply_zero, parallelPairCurve_apply_one,
        parallelPairCurve_apply_two, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, e,
        Real.sin_pi_sub, h2, mul_zero]
      exact ⟨add_comm _ _, trivial, trivial⟩

/-- The parameters of the two double points of the curve `Knot.parallelPairCurve`: the first
double point is passed at `0` and at `π/2`, the second at `π` and at `3π/2`. -/
def parallelPairBranch : Fin 2 → Bool → Fin 1 × ℝ
  | 0, true => (0, 0)
  | 0, false => (0, Real.pi / 2)
  | 1, true => (0, Real.pi)
  | 1, false => (0, 3 * Real.pi / 2)

/-- The branch `true` of the first double point of `parallelPairCurve` is at the parameter `0`. -/
theorem parallelPairBranch_zero_true : parallelPairBranch 0 true = (0, 0) := rfl

/-- The branch `false` of the first double point of `parallelPairCurve` is at the parameter `π / 2`.
-/
theorem parallelPairBranch_zero_false : parallelPairBranch 0 false = (0, Real.pi / 2) := rfl

/-- The branch `true` of the second double point of `parallelPairCurve` is at the parameter `π`. -/
theorem parallelPairBranch_one_true : parallelPairBranch 1 true = (0, Real.pi) := rfl

/-- The branch `false` of the second double point of `parallelPairCurve` is at the parameter `3 * π
/ 2`. -/
theorem parallelPairBranch_one_false :
    parallelPairBranch 1 false = (0, 3 * Real.pi / 2) := rfl

/-- The four parameters of the double points of `Knot.parallelPairCurve` lie in `[0, 2π)`. -/
theorem parallelPairBranch_mem (j : Fin 2) (b : Bool) :
    0 ≤ (parallelPairBranch j b).2 ∧ (parallelPairBranch j b).2 < 2 * Real.pi := by
  have hpi := Real.pi_pos
  fin_cases j <;> cases b
  · exact ⟨by change (0 : ℝ) ≤ Real.pi / 2; linarith, by change Real.pi / 2 < 2 * Real.pi; linarith⟩
  · exact ⟨le_refl (0 : ℝ), by change (0 : ℝ) < 2 * Real.pi; linarith⟩
  · exact ⟨by change (0 : ℝ) ≤ 3 * Real.pi / 2; linarith,
      by change 3 * Real.pi / 2 < 2 * Real.pi; linarith⟩
  · exact ⟨by change (0 : ℝ) ≤ Real.pi; linarith, by change Real.pi < 2 * Real.pi; linarith⟩

/-- **The order 1122.**  Going once around the curve `Knot.parallelPairCurve` from the parameter
`0`, one passes the first double point twice and then the second double point twice. -/
theorem parallelPairBranch_lt :
    (parallelPairBranch 0 true).2 < (parallelPairBranch 0 false).2 ∧
      (parallelPairBranch 0 false).2 < (parallelPairBranch 1 true).2 ∧
        (parallelPairBranch 1 true).2 < (parallelPairBranch 1 false).2 := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · change (0 : ℝ) < Real.pi / 2
    linarith
  · change Real.pi / 2 < Real.pi
    linarith
  · change Real.pi < 3 * Real.pi / 2
    linarith

/-- The four parameters of the double points of `Knot.parallelPairCurve` are four different
points of the circle. -/
theorem parallelPairBranch_injective (j : Fin 2) (b : Bool) (j' : Fin 2) (b' : Bool)
    (h : SameParam (parallelPairBranch j b) (parallelPairBranch j' b')) : j = j' ∧ b = b' := by
  have hpi := Real.pi_pos
  have h1 := h.eq_of_abs_sub_lt (abs_sub_lt_of_nonneg_of_lt (parallelPairBranch_mem j b).1
    (parallelPairBranch_mem j b).2 (parallelPairBranch_mem j' b').1
    (parallelPairBranch_mem j' b').2)
  have h2 : (parallelPairBranch j b).2 = (parallelPairBranch j' b').2 := congrArg Prod.snd h1
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    first
    | exact ⟨rfl, rfl⟩
    | (exfalso
       simp only [parallelPairBranch] at h2
       linarith)

/-- The coincidences of the curve with two double points in the order 1122: two parameter points
have the same image exactly when they are the same point of the circle or the two parameters of
one of the two double points. -/
theorem parallelPairCurve_eq_iff_branch (p q : Fin 1 × ℝ) :
    parallelPairCurve p.2 = parallelPairCurve q.2 ↔
      SameParam p q ∨
        ∃ j b, SameParam p (parallelPairBranch j b) ∧ SameParam q (parallelPairBranch j !b) := by
  rw [parallelPairCurve_eq_iff]
  constructor
  · rintro (h | ⟨h2, k, hk⟩)
    · exact Or.inl ⟨Subsingleton.elim _ _, h⟩
    · right
      rcases sin_two_mul_eq_zero_iff.1 h2 with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨0, false, ⟨Subsingleton.elim _ _, k - m, ?_⟩, ⟨Subsingleton.elim _ _, m, hm⟩⟩
        change p.2 - Real.pi / 2 = ((k - m : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        linarith
      · refine ⟨0, true, ⟨Subsingleton.elim _ _, k - m, ?_⟩, ⟨Subsingleton.elim _ _, m, hm⟩⟩
        change p.2 - 0 = ((k - m : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        linarith
      · refine ⟨1, false, ⟨Subsingleton.elim _ _, k - m - 1, ?_⟩, ⟨Subsingleton.elim _ _, m, hm⟩⟩
        change p.2 - 3 * Real.pi / 2 = ((k - m - 1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        linarith
      · refine ⟨1, true, ⟨Subsingleton.elim _ _, k - m - 1, ?_⟩, ⟨Subsingleton.elim _ _, m, hm⟩⟩
        change p.2 - Real.pi = ((k - m - 1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        linarith
  · rintro (⟨-, h⟩ | ⟨j, b, ⟨-, m, hm⟩, ⟨-, m', hm'⟩⟩)
    · exact Or.inl h
    · right
      fin_cases j <;> cases b
      · have hm : p.2 - Real.pi / 2 = m * (2 * Real.pi) := hm
        have hm' : q.2 - 0 = m' * (2 * Real.pi) := hm'
        exact ⟨sin_two_mul_eq_zero_iff.2 (Or.inl ⟨m', hm'⟩), m + m', by push_cast; linarith⟩
      · have hm : p.2 - 0 = m * (2 * Real.pi) := hm
        have hm' : q.2 - Real.pi / 2 = m' * (2 * Real.pi) := hm'
        exact ⟨sin_two_mul_eq_zero_iff.2 (Or.inr (Or.inl ⟨m', hm'⟩)), m + m',
          by push_cast; linarith⟩
      · have hm : p.2 - 3 * Real.pi / 2 = m * (2 * Real.pi) := hm
        have hm' : q.2 - Real.pi = m' * (2 * Real.pi) := hm'
        exact ⟨sin_two_mul_eq_zero_iff.2 (Or.inr (Or.inr (Or.inl ⟨m', hm'⟩))), m + m' + 1,
          by push_cast; linarith⟩
      · have hm : p.2 - Real.pi = m * (2 * Real.pi) := hm
        have hm' : q.2 - 3 * Real.pi / 2 = m' * (2 * Real.pi) := hm'
        exact ⟨sin_two_mul_eq_zero_iff.2 (Or.inr (Or.inr (Or.inr ⟨m', hm'⟩))), m + m' + 1,
          by push_cast; linarith⟩

/-- The velocity of the curve `Knot.parallelPairCurve` at a parameter with given sine and
cosine. -/
theorem deriv_parallelPairCurve_of_eq {t σ κ : ℝ} (hs : Real.sin t = σ) (hc : Real.cos t = κ) :
    deriv parallelPairCurve t =
      !₂[κ - σ, (κ + σ) * (2 * σ * κ) + (σ - κ) * (2 * (2 * κ ^ 2 - 1)), 0] := by
  rw [deriv_parallelPairCurve, Real.sin_two_mul, Real.cos_two_mul, hs, hc]

/-- The velocity of the first branch through the first double point of `Knot.parallelPairCurve`. -/
theorem deriv_parallelPairCurve_zero : deriv parallelPairCurve 0 = !₂[1, -2, 0] := by
  rw [deriv_parallelPairCurve_of_eq Real.sin_zero Real.cos_zero]
  norm_num

/-- The velocity of the second branch through the first double point of
`Knot.parallelPairCurve`. -/
theorem deriv_parallelPairCurve_pi_div_two :
    deriv parallelPairCurve (Real.pi / 2) = !₂[-1, -2, 0] := by
  rw [deriv_parallelPairCurve_of_eq Real.sin_pi_div_two Real.cos_pi_div_two]
  norm_num

/-- The velocity of the first branch through the second double point of
`Knot.parallelPairCurve`. -/
theorem deriv_parallelPairCurve_pi : deriv parallelPairCurve Real.pi = !₂[-1, 2, 0] := by
  rw [deriv_parallelPairCurve_of_eq Real.sin_pi Real.cos_pi]
  norm_num

/-- The velocity of the second branch through the second double point of
`Knot.parallelPairCurve`. -/
theorem deriv_parallelPairCurve_three_pi_div_two :
    deriv parallelPairCurve (3 * Real.pi / 2) = !₂[1, 2, 0] := by
  rw [deriv_parallelPairCurve_of_eq sin_three_quarters_turn cos_three_quarters_turn]
  norm_num

/-- At each double point of `Knot.parallelPairCurve` the two branches have linearly independent
velocities. -/
theorem parallelPairCurve_transversal (j : Fin 2) :
    LinearIndependent ℝ
      ![deriv parallelPairCurve (parallelPairBranch j true).2,
        deriv parallelPairCurve (parallelPairBranch j false).2] := by
  fin_cases j
  · change LinearIndependent ℝ
      ![deriv parallelPairCurve 0, deriv parallelPairCurve (Real.pi / 2)]
    rw [deriv_parallelPairCurve_zero, deriv_parallelPairCurve_pi_div_two]
    apply linearIndependent_two
    intro x y h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    constructor <;> linarith
  · change LinearIndependent ℝ
      ![deriv parallelPairCurve Real.pi, deriv parallelPairCurve (3 * Real.pi / 2)]
    rw [deriv_parallelPairCurve_pi, deriv_parallelPairCurve_three_pi_div_two]
    apply linearIndependent_two
    intro x y h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    constructor <;> linarith

/-- The plane curve `t ↦ (cos t + sin t, (sin t - cos t) sin 2t, 0)` as a singular knot with two
double points, `(1, 0, 0)` and `(-1, 0, 0)`, which are met in the order 1, 1, 2, 2 along the
curve: the first at the parameters `0` and `π/2`, the second at `π` and `3π/2`. -/
def parallelPairKnot :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2 :=
  MarkedSingularLink.ofContDiff (fun _ => parallelPairCurve) parallelPairBranch
    (fun _ => contDiff_parallelPairCurve) (fun _ => deriv_parallelPairCurve_ne_zero)
    parallelPairCurve_eq_iff_branch parallelPairBranch_injective parallelPairCurve_transversal

/-- The component of the singular knot `parallelPairKnot` is the curve `parallelPairCurve`. -/
theorem parallelPairKnot_apply (i : Fin 1) (t : ℝ) :
    parallelPairKnot i t = parallelPairCurve t := rfl

/-- The double points of the singular knot `parallelPairKnot` are at the parameters
`parallelPairBranch`. -/
theorem parallelPairKnot_branch : parallelPairKnot.branch = parallelPairBranch := rfl

/-- The first double point of `Knot.parallelPairCurve` is the point `(1, 0, 0)`. -/
theorem parallelPairCurve_zero : parallelPairCurve 0 = !₂[1, 0, 0] := by
  simp [parallelPairCurve]

/-- The second double point of `Knot.parallelPairCurve` is the point `(-1, 0, 0)`. -/
theorem parallelPairCurve_pi : parallelPairCurve Real.pi = !₂[-1, 0, 0] := by
  simp [parallelPairCurve]

/-! ### Two double points in the order 1212 -/

/-- Polar coordinates of a point of the plane other than the origin are unique: if
`r (cos a, sin a) = r' (cos b, sin b)` with `r` and `r'` positive, then `r = r'` and the angles
`a` and `b` have the same cosine and the same sine. -/
theorem eq_of_mul_cos_eq_of_mul_sin_eq {r r' a b : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hc : r * Real.cos a = r' * Real.cos b) (hs : r * Real.sin a = r' * Real.sin b) :
    r = r' ∧ Real.cos a = Real.cos b ∧ Real.sin a = Real.sin b := by
  have hsq : r ^ 2 = r' ^ 2 := by
    linear_combination (r * Real.cos a + r' * Real.cos b) * hc +
      (r * Real.sin a + r' * Real.sin b) * hs - r ^ 2 * Real.sin_sq_add_cos_sq a +
      r' ^ 2 * Real.sin_sq_add_cos_sq b
  have hrr : r = r' := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 hsq
  subst hrr
  exact ⟨rfl, mul_left_cancel₀ hr.ne' hc, mul_left_cancel₀ hr.ne' hs⟩

/-- The distance `2 + sin 2t cos t` of the curve `Knot.crossedPairCurve` from the vertical axis is
at least `1`. -/
theorem one_le_two_add_sin_two_mul_mul_cos (t : ℝ) :
    1 ≤ 2 + Real.sin (2 * t) * Real.cos t := by
  have h1 := mul_nonneg (sub_nonneg.2 (Real.neg_one_le_sin (2 * t)))
    (sub_nonneg.2 (Real.neg_one_le_cos t))
  have h2 := mul_nonneg (sub_nonneg.2 (Real.sin_le_one (2 * t))) (sub_nonneg.2 (Real.cos_le_one t))
  nlinarith

/-- The curve `t ↦ ((2 + sin 2t cos t) cos 2t, (2 + sin 2t cos t) sin 2t, sin 2t sin t)`: it runs
twice around the vertical axis and meets itself at the points `(2, 0, 0)` and `(-2, 0, 0)`. -/
def crossedPairCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + Real.sin (2 * t) * Real.cos t) * Real.cos (2 * t),
    (2 + Real.sin (2 * t) * Real.cos t) * Real.sin (2 * t), Real.sin (2 * t) * Real.sin t]

/-- The first coordinate of `crossedPairCurve t` is `(2 + sin (2 * t) * cos t) * cos (2 * t)`. -/
theorem crossedPairCurve_apply_zero (t : ℝ) :
    crossedPairCurve t 0 = (2 + Real.sin (2 * t) * Real.cos t) * Real.cos (2 * t) := rfl

/-- The second coordinate of `crossedPairCurve t` is `(2 + sin (2 * t) * cos t) * sin (2 * t)`. -/
theorem crossedPairCurve_apply_one (t : ℝ) :
    crossedPairCurve t 1 = (2 + Real.sin (2 * t) * Real.cos t) * Real.sin (2 * t) := rfl

/-- The third coordinate of `crossedPairCurve t` is `sin (2 * t) * sin t`. -/
theorem crossedPairCurve_apply_two (t : ℝ) :
    crossedPairCurve t 2 = Real.sin (2 * t) * Real.sin t := rfl

/-- The curve with two double points in the order 1212 is smooth. -/
theorem contDiff_crossedPairCurve : ContDiff ℝ ∞ crossedPairCurve := by
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * t) := Real.contDiff_sin.comp h2
  have hc : ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * t) := Real.contDiff_cos.comp h2
  have hr : ContDiff ℝ ∞ fun t : ℝ => 2 + Real.sin (2 * t) * Real.cos t :=
    contDiff_const.add (hs.mul Real.contDiff_cos)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hr.mul hc
  · exact hr.mul hs
  · exact hs.mul Real.contDiff_sin

/-- The curve with two double points in the order 1212 has period `2π`. -/
theorem periodic_crossedPairCurve : Function.Periodic crossedPairCurve (2 * Real.pi) := by
  intro t
  have h : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  simp only [crossedPairCurve, Real.cos_add_two_pi, Real.sin_add_two_pi, h]

/-- The velocity of the curve with two double points in the order 1212. -/
theorem hasDerivAt_crossedPairCurve (t : ℝ) :
    HasDerivAt crossedPairCurve
      (!₂[(2 * Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t) * Real.cos (2 * t) -
            2 * (2 + Real.sin (2 * t) * Real.cos t) * Real.sin (2 * t),
          (2 * Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t) * Real.sin (2 * t) +
            2 * (2 + Real.sin (2 * t) * Real.cos t) * Real.cos (2 * t),
          2 * Real.cos (2 * t) * Real.sin t + Real.sin (2 * t) * Real.cos t] :
        EuclideanSpace ℝ (Fin 3)) t := by
  have hr : HasDerivAt (fun s : ℝ => 2 + Real.sin (2 * s) * Real.cos s)
      (2 * Real.cos (2 * t) * Real.cos t + Real.sin (2 * t) * -Real.sin t) t :=
    ((hasDerivAt_sin_mul 2 t).mul (Real.hasDerivAt_cos t)).const_add 2
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h : HasDerivAt
        (fun s : ℝ => (2 + Real.sin (2 * s) * Real.cos s) * Real.cos (2 * s))
        ((2 * Real.cos (2 * t) * Real.cos t + Real.sin (2 * t) * -Real.sin t) * Real.cos (2 * t) +
          (2 + Real.sin (2 * t) * Real.cos t) * -(2 * Real.sin (2 * t))) t :=
      hr.mul (hasDerivAt_cos_mul 2 t)
    refine h.congr_deriv ?_
    change _ = (2 * Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t) *
      Real.cos (2 * t) - 2 * (2 + Real.sin (2 * t) * Real.cos t) * Real.sin (2 * t)
    ring
  · have h : HasDerivAt
        (fun s : ℝ => (2 + Real.sin (2 * s) * Real.cos s) * Real.sin (2 * s))
        ((2 * Real.cos (2 * t) * Real.cos t + Real.sin (2 * t) * -Real.sin t) * Real.sin (2 * t) +
          (2 + Real.sin (2 * t) * Real.cos t) * (2 * Real.cos (2 * t))) t :=
      hr.mul (hasDerivAt_sin_mul 2 t)
    refine h.congr_deriv ?_
    change _ = (2 * Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t) *
      Real.sin (2 * t) + 2 * (2 + Real.sin (2 * t) * Real.cos t) * Real.cos (2 * t)
    ring
  · have h : HasDerivAt (fun s : ℝ => Real.sin (2 * s) * Real.sin s)
        (2 * Real.cos (2 * t) * Real.sin t + Real.sin (2 * t) * Real.cos t) t :=
      (hasDerivAt_sin_mul 2 t).mul (Real.hasDerivAt_sin t)
    exact h

/-- The velocity of the curve `crossedPairCurve` at the parameter `t`. -/
theorem deriv_crossedPairCurve (t : ℝ) :
    deriv crossedPairCurve t =
      !₂[(2 * Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t) * Real.cos (2 * t) -
            2 * (2 + Real.sin (2 * t) * Real.cos t) * Real.sin (2 * t),
          (2 * Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t) * Real.sin (2 * t) +
            2 * (2 + Real.sin (2 * t) * Real.cos t) * Real.cos (2 * t),
          2 * Real.cos (2 * t) * Real.sin t + Real.sin (2 * t) * Real.cos t] :=
  (hasDerivAt_crossedPairCurve t).deriv

/-- The velocity of the curve with two double points in the order 1212 vanishes nowhere. -/
theorem deriv_crossedPairCurve_ne_zero (t : ℝ) : deriv crossedPairCurve t ≠ 0 := by
  rw [deriv_crossedPairCurve]
  intro h
  have h0 : (2 * Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t) *
      Real.cos (2 * t) - 2 * (2 + Real.sin (2 * t) * Real.cos t) * Real.sin (2 * t) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (2 * Real.cos (2 * t) * Real.cos t - Real.sin (2 * t) * Real.sin t) *
      Real.sin (2 * t) + 2 * (2 + Real.sin (2 * t) * Real.cos t) * Real.cos (2 * t) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 := Real.sin_sq_add_cos_sq (2 * t)
  have h3 := one_le_two_add_sin_two_mul_mul_cos t
  have h4 : 2 * (2 + Real.sin (2 * t) * Real.cos t) = 0 := by
    linear_combination Real.cos (2 * t) * h1 - Real.sin (2 * t) * h0 -
      2 * (2 + Real.sin (2 * t) * Real.cos t) * h2
  linarith

/-- **Coincidences of the curve with two double points in the order 1212.**  Two parameters `s`
and `t` have the same image exactly when they differ by a multiple of `2π`, or `t` is one of
`0`, `π/2`, `π`, `3π/2` modulo `2π` and `s` is `t + π` modulo `2π`. -/
theorem crossedPairCurve_eq_iff {s t : ℝ} :
    crossedPairCurve s = crossedPairCurve t ↔
      (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        (Real.sin (2 * t) = 0 ∧ ∃ k : ℤ, s - (t + Real.pi) = k * (2 * Real.pi)) := by
  constructor
  · intro h
    rw [Vassiliev.euclidean3_eq_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [crossedPairCurve_apply_zero, crossedPairCurve_apply_one,
      crossedPairCurve_apply_two] at h0 h1 h2
    obtain ⟨hr, hc, hs⟩ := eq_of_mul_cos_eq_of_mul_sin_eq
      (lt_of_lt_of_le one_pos (one_le_two_add_sin_two_mul_mul_cos s))
      (lt_of_lt_of_le one_pos (one_le_two_add_sin_two_mul_mul_cos t)) h0 h1
    obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs
    rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
    · rw [hj] at hk
      push_cast at hk
      exact Or.inl ⟨j, by linarith⟩
    · rw [hj] at hk
      push_cast at hk
      have es : s = t + Real.pi + (j : ℤ) * (2 * Real.pi) := by linarith
      have hsin : Real.sin s = -Real.sin t := by
        rw [es, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
      have hcos : Real.cos s = -Real.cos t := by
        rw [es, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
      rw [hs, hcos] at hr
      rw [hs, hsin] at h2
      have hA : Real.sin (2 * t) * Real.cos t = 0 := by linarith
      have hB : Real.sin (2 * t) * Real.sin t = 0 := by linarith
      refine Or.inr ⟨?_, j, by linarith⟩
      by_contra hne
      have hc0 : Real.cos t = 0 := (mul_eq_zero.1 hA).resolve_left hne
      have hs0 : Real.sin t = 0 := (mul_eq_zero.1 hB).resolve_left hne
      have h3 := Real.sin_sq_add_cos_sq t
      rw [hc0, hs0] at h3
      norm_num at h3
  · rintro (h | ⟨h2, h⟩)
    · exact eq_of_periodic_of_sub_eq_int_mul periodic_crossedPairCurve h
    · rw [eq_of_periodic_of_sub_eq_int_mul periodic_crossedPairCurve h, Vassiliev.euclidean3_eq_iff]
      have e : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
      simp only [crossedPairCurve_apply_zero, crossedPairCurve_apply_one,
        crossedPairCurve_apply_two, e, Real.sin_add_two_pi, Real.cos_add_two_pi, h2, zero_mul,
        mul_zero, add_zero]
      exact ⟨trivial, trivial, trivial⟩

/-- The parameters of the two double points of the curve `Knot.crossedPairCurve`: the first
double point is passed at `0` and at `π`, the second at `π/2` and at `3π/2`. -/
def crossedPairBranch : Fin 2 → Bool → Fin 1 × ℝ
  | 0, true => (0, 0)
  | 0, false => (0, Real.pi)
  | 1, true => (0, Real.pi / 2)
  | 1, false => (0, 3 * Real.pi / 2)

/-- The branch `true` of the first double point of `crossedPairCurve` is at the parameter `0`. -/
theorem crossedPairBranch_zero_true : crossedPairBranch 0 true = (0, 0) := rfl

/-- The branch `false` of the first double point of `crossedPairCurve` is at the parameter `π`. -/
theorem crossedPairBranch_zero_false : crossedPairBranch 0 false = (0, Real.pi) := rfl

/-- The branch `true` of the second double point of `crossedPairCurve` is at the parameter `π / 2`.
-/
theorem crossedPairBranch_one_true : crossedPairBranch 1 true = (0, Real.pi / 2) := rfl

/-- The branch `false` of the second double point of `crossedPairCurve` is at the parameter `3 * π /
2`. -/
theorem crossedPairBranch_one_false :
    crossedPairBranch 1 false = (0, 3 * Real.pi / 2) := rfl

/-- The four parameters of the double points of `Knot.crossedPairCurve` lie in `[0, 2π)`. -/
theorem crossedPairBranch_mem (j : Fin 2) (b : Bool) :
    0 ≤ (crossedPairBranch j b).2 ∧ (crossedPairBranch j b).2 < 2 * Real.pi := by
  have hpi := Real.pi_pos
  fin_cases j <;> cases b
  · exact ⟨by change (0 : ℝ) ≤ Real.pi; linarith, by change Real.pi < 2 * Real.pi; linarith⟩
  · exact ⟨le_refl (0 : ℝ), by change (0 : ℝ) < 2 * Real.pi; linarith⟩
  · exact ⟨by change (0 : ℝ) ≤ 3 * Real.pi / 2; linarith,
      by change 3 * Real.pi / 2 < 2 * Real.pi; linarith⟩
  · exact ⟨by change (0 : ℝ) ≤ Real.pi / 2; linarith, by change Real.pi / 2 < 2 * Real.pi; linarith⟩

/-- **The order 1212.**  Going once around the curve `Knot.crossedPairCurve` from the parameter
`0`, one passes the first double point, then the second, then the first again and then the second
again. -/
theorem crossedPairBranch_lt :
    (crossedPairBranch 0 true).2 < (crossedPairBranch 1 true).2 ∧
      (crossedPairBranch 1 true).2 < (crossedPairBranch 0 false).2 ∧
        (crossedPairBranch 0 false).2 < (crossedPairBranch 1 false).2 := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · change (0 : ℝ) < Real.pi / 2
    linarith
  · change Real.pi / 2 < Real.pi
    linarith
  · change Real.pi < 3 * Real.pi / 2
    linarith

/-- The four parameters of the double points of `Knot.crossedPairCurve` are four different points
of the circle. -/
theorem crossedPairBranch_injective (j : Fin 2) (b : Bool) (j' : Fin 2) (b' : Bool)
    (h : SameParam (crossedPairBranch j b) (crossedPairBranch j' b')) : j = j' ∧ b = b' := by
  have hpi := Real.pi_pos
  have h1 := h.eq_of_abs_sub_lt (abs_sub_lt_of_nonneg_of_lt (crossedPairBranch_mem j b).1
    (crossedPairBranch_mem j b).2 (crossedPairBranch_mem j' b').1 (crossedPairBranch_mem j' b').2)
  have h2 : (crossedPairBranch j b).2 = (crossedPairBranch j' b').2 := congrArg Prod.snd h1
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;>
    first
    | exact ⟨rfl, rfl⟩
    | (exfalso
       simp only [crossedPairBranch] at h2
       linarith)

/-- The coincidences of the curve with two double points in the order 1212: two parameter points
have the same image exactly when they are the same point of the circle or the two parameters of
one of the two double points. -/
theorem crossedPairCurve_eq_iff_branch (p q : Fin 1 × ℝ) :
    crossedPairCurve p.2 = crossedPairCurve q.2 ↔
      SameParam p q ∨
        ∃ j b, SameParam p (crossedPairBranch j b) ∧ SameParam q (crossedPairBranch j !b) := by
  rw [crossedPairCurve_eq_iff]
  constructor
  · rintro (h | ⟨h2, k, hk⟩)
    · exact Or.inl ⟨Subsingleton.elim _ _, h⟩
    · right
      rcases sin_two_mul_eq_zero_iff.1 h2 with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨0, false, ⟨Subsingleton.elim _ _, k + m, ?_⟩, ⟨Subsingleton.elim _ _, m, hm⟩⟩
        change p.2 - Real.pi = ((k + m : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        linarith
      · refine ⟨1, false, ⟨Subsingleton.elim _ _, k + m, ?_⟩, ⟨Subsingleton.elim _ _, m, hm⟩⟩
        change p.2 - 3 * Real.pi / 2 = ((k + m : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        linarith
      · refine ⟨0, true, ⟨Subsingleton.elim _ _, k + m + 1, ?_⟩, ⟨Subsingleton.elim _ _, m, hm⟩⟩
        change p.2 - 0 = ((k + m + 1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        linarith
      · refine ⟨1, true, ⟨Subsingleton.elim _ _, k + m + 1, ?_⟩, ⟨Subsingleton.elim _ _, m, hm⟩⟩
        change p.2 - Real.pi / 2 = ((k + m + 1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        linarith
  · rintro (⟨-, h⟩ | ⟨j, b, ⟨-, m, hm⟩, ⟨-, m', hm'⟩⟩)
    · exact Or.inl h
    · right
      fin_cases j <;> cases b
      · have hm : p.2 - Real.pi = m * (2 * Real.pi) := hm
        have hm' : q.2 - 0 = m' * (2 * Real.pi) := hm'
        exact ⟨sin_two_mul_eq_zero_iff.2 (Or.inl ⟨m', hm'⟩), m - m', by push_cast; linarith⟩
      · have hm : p.2 - 0 = m * (2 * Real.pi) := hm
        have hm' : q.2 - Real.pi = m' * (2 * Real.pi) := hm'
        exact ⟨sin_two_mul_eq_zero_iff.2 (Or.inr (Or.inr (Or.inl ⟨m', hm'⟩))), m - m' - 1,
          by push_cast; linarith⟩
      · have hm : p.2 - 3 * Real.pi / 2 = m * (2 * Real.pi) := hm
        have hm' : q.2 - Real.pi / 2 = m' * (2 * Real.pi) := hm'
        exact ⟨sin_two_mul_eq_zero_iff.2 (Or.inr (Or.inl ⟨m', hm'⟩)), m - m',
          by push_cast; linarith⟩
      · have hm : p.2 - Real.pi / 2 = m * (2 * Real.pi) := hm
        have hm' : q.2 - 3 * Real.pi / 2 = m' * (2 * Real.pi) := hm'
        exact ⟨sin_two_mul_eq_zero_iff.2 (Or.inr (Or.inr (Or.inr ⟨m', hm'⟩))), m - m' - 1,
          by push_cast; linarith⟩

/-- The velocity of the curve `Knot.crossedPairCurve` at a parameter with given sine and
cosine. -/
theorem deriv_crossedPairCurve_of_eq {t σ κ : ℝ} (hs : Real.sin t = σ) (hc : Real.cos t = κ) :
    deriv crossedPairCurve t =
      !₂[(2 * (2 * κ ^ 2 - 1) * κ - 2 * σ * κ * σ) * (2 * κ ^ 2 - 1) -
            2 * (2 + 2 * σ * κ * κ) * (2 * σ * κ),
          (2 * (2 * κ ^ 2 - 1) * κ - 2 * σ * κ * σ) * (2 * σ * κ) +
            2 * (2 + 2 * σ * κ * κ) * (2 * κ ^ 2 - 1),
          2 * (2 * κ ^ 2 - 1) * σ + 2 * σ * κ * κ] := by
  rw [deriv_crossedPairCurve, Real.sin_two_mul, Real.cos_two_mul, hs, hc]

/-- The velocity of the first branch through the first double point of `Knot.crossedPairCurve`. -/
theorem deriv_crossedPairCurve_zero : deriv crossedPairCurve 0 = !₂[2, 4, 0] := by
  rw [deriv_crossedPairCurve_of_eq Real.sin_zero Real.cos_zero]
  norm_num

/-- The velocity of the second branch through the first double point of
`Knot.crossedPairCurve`. -/
theorem deriv_crossedPairCurve_pi : deriv crossedPairCurve Real.pi = !₂[-2, 4, 0] := by
  rw [deriv_crossedPairCurve_of_eq Real.sin_pi Real.cos_pi]
  norm_num

/-- The velocity of the first branch through the second double point of
`Knot.crossedPairCurve`. -/
theorem deriv_crossedPairCurve_pi_div_two :
    deriv crossedPairCurve (Real.pi / 2) = !₂[0, -4, -2] := by
  rw [deriv_crossedPairCurve_of_eq Real.sin_pi_div_two Real.cos_pi_div_two]
  norm_num

/-- The velocity of the second branch through the second double point of
`Knot.crossedPairCurve`. -/
theorem deriv_crossedPairCurve_three_pi_div_two :
    deriv crossedPairCurve (3 * Real.pi / 2) = !₂[0, -4, 2] := by
  rw [deriv_crossedPairCurve_of_eq sin_three_quarters_turn cos_three_quarters_turn]
  norm_num

/-- At each double point of `Knot.crossedPairCurve` the two branches have linearly independent
velocities. -/
theorem crossedPairCurve_transversal (j : Fin 2) :
    LinearIndependent ℝ
      ![deriv crossedPairCurve (crossedPairBranch j true).2,
        deriv crossedPairCurve (crossedPairBranch j false).2] := by
  fin_cases j
  · change LinearIndependent ℝ ![deriv crossedPairCurve 0, deriv crossedPairCurve Real.pi]
    rw [deriv_crossedPairCurve_zero, deriv_crossedPairCurve_pi]
    apply linearIndependent_two
    intro x y h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    constructor <;> linarith
  · change LinearIndependent ℝ
      ![deriv crossedPairCurve (Real.pi / 2), deriv crossedPairCurve (3 * Real.pi / 2)]
    rw [deriv_crossedPairCurve_pi_div_two, deriv_crossedPairCurve_three_pi_div_two]
    apply linearIndependent_two
    intro x y h
    have h1 := h 1
    have h2 := h 2
    simp at h1 h2
    constructor <;> linarith

/-- The curve `t ↦ ((2 + sin 2t cos t) cos 2t, (2 + sin 2t cos t) sin 2t, sin 2t sin t)` as a
singular knot with two double points, `(2, 0, 0)` and `(-2, 0, 0)`, which are met in the order
1, 2, 1, 2 along the curve: the first at the parameters `0` and `π`, the second at `π/2` and
`3π/2`. -/
def crossedPairKnot :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2 :=
  MarkedSingularLink.ofContDiff (fun _ => crossedPairCurve) crossedPairBranch
    (fun _ => contDiff_crossedPairCurve) (fun _ => deriv_crossedPairCurve_ne_zero)
    crossedPairCurve_eq_iff_branch crossedPairBranch_injective crossedPairCurve_transversal

/-- The component of the singular knot `crossedPairKnot` is the curve `crossedPairCurve`. -/
theorem crossedPairKnot_apply (i : Fin 1) (t : ℝ) :
    crossedPairKnot i t = crossedPairCurve t := rfl

/-- The double points of the singular knot `crossedPairKnot` are at the parameters
`crossedPairBranch`. -/
theorem crossedPairKnot_branch : crossedPairKnot.branch = crossedPairBranch := rfl

/-- The first double point of `Knot.crossedPairCurve` is the point `(2, 0, 0)`. -/
theorem crossedPairCurve_zero : crossedPairCurve 0 = !₂[2, 0, 0] := by
  simp [crossedPairCurve]

/-- The second double point of `Knot.crossedPairCurve` is the point `(-2, 0, 0)`. -/
theorem crossedPairCurve_pi_div_two : crossedPairCurve (Real.pi / 2) = !₂[-2, 0, 0] := by
  have h : 2 * (Real.pi / 2) = Real.pi := by ring
  simp [crossedPairCurve, h]

end Knot
