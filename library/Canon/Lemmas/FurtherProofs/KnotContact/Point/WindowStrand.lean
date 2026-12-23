/-
A strand that is a given one near one room between two slices, and simple elsewhere.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Strands
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A strand for one room

The radius of a sliced strand has its extrema at the slices, the multiples of `π / (2 m)`.  Near the
room between two neighbouring slices it is continued to a radius whose values at all other slices
are far off, and which can be deformed until the two extrema at the ends of the room have cancelled:
from the next rooms on it is an exponential function, as large or as small as one likes.

## Main results

* `KnotContact.Thin.exists_window_strand`: the strand, and its deformation.
-/

open Braid Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

/-- A smooth bump about the multiples of `2 π`: it is `1` where `cos x` is at least `p` and `0`
where `cos x` is at most `q`. -/
private def bump (p q x : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos x - q) / (p - q))

section Bump

variable {p q x : ℝ}

private theorem contDiff_bump : ContDiff ℝ ∞ (bump p q) :=
  Real.smoothTransition.contDiff.comp ((Real.contDiff_cos.sub contDiff_const).div_const _)

private theorem bump_eq_one (hpq : q < p) (hx : p ≤ Real.cos x) : bump p q x = 1 :=
  Real.smoothTransition.eq_one_iff_one_le.2 <| by
    rw [one_le_div (by linarith)]
    linarith

private theorem bump_eq_zero (hpq : q < p) (hx : Real.cos x ≤ q) : bump p q x = 0 :=
  Real.smoothTransition.zero_of_nonpos <| div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

private theorem bump_nonneg : 0 ≤ bump p q x :=
  Real.smoothTransition.nonneg _

private theorem bump_le_one : bump p q x ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem periodic_bump : Function.Periodic (bump p q) (2 * Real.pi) := fun x => by
  simp [bump, Real.cos_add_two_pi]

private theorem deriv_bump_mul_sin_nonpos (hpq : q < p) : deriv (bump p q) x * Real.sin x ≤ 0 := by
  have h1 : HasDerivAt (fun x => (Real.cos x - q) / (p - q)) (-Real.sin x / (p - q)) x := by
    simpa using ((Real.hasDerivAt_cos x).sub_const q).div_const (p - q)
  have h2 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((Real.cos x - q) / (p - q))) ((Real.cos x - q) / (p - q)) :=
    (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp)).differentiableAt.hasDerivAt
  have h3 : deriv (bump p q) x = _ := (h2.comp x h1).deriv
  have h4 := Real.smoothTransition.monotone.deriv_nonneg (x := (Real.cos x - q) / (p - q))
  rw [h3, show ∀ a : ℝ, a * (-Real.sin x / (p - q)) * Real.sin x =
    -(a * (Real.sin x ^ 2 / (p - q))) from fun a => by ring]
  exact neg_nonpos.2 (mul_nonneg h4 (div_nonneg (sq_nonneg _) (by linarith)))

/-- A function near `0`, continued with the period `2 π` and cut off. -/
private theorem contDiff_bump_mul (hq : 0 < q) (hpq : q < p) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => bump p q x * f (Real.arcsin (Real.sin x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < Real.cos x
  · have h1 : Real.sin x ≠ -1 := fun h => by nlinarith [Real.sin_sq_add_cos_sq x]
    have h2 : Real.sin x ≠ 1 := fun h => by nlinarith [Real.sin_sq_add_cos_sq x]
    exact contDiff_bump.contDiffAt.mul (hf.contDiffAt.comp x
      ((Real.contDiffAt_arcsin h1 h2).comp x Real.contDiff_sin.contDiffAt))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Real.continuous_cos.continuousAt.eventually_lt continuousAt_const
      ((not_lt.1 hx).trans_lt hq)] with y hy
    rw [bump_eq_zero hpq hy.le, zero_mul]

end Bump

private theorem periodic_deriv {f : ℝ → ℝ} {c : ℝ} (h : Function.Periodic f c) :
    Function.Periodic (deriv f) c := fun x => by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · x) (funext fun y => h y)

section Angles

variable {m : ℕ} {x : ℝ}

private theorem cos_mul_abs : Real.cos (2 * m * |x|) = Real.cos (2 * m * x) := by
  rcases abs_choice x with h | h <;> simp [h]

private theorem abs_sin_mul_abs : |Real.sin (2 * m * |x|)| = |Real.sin (2 * m * x)| := by
  rcases abs_choice x with h | h <;> simp [h]

/-- Between the room and the next slice the cosine is negative. -/
private theorem cos_neg (hm : 0 < m) (h1 : Real.pi / (4 * m) < |x|)
    (h2 : |x| ≤ 2 * Real.pi / (3 * m)) : Real.cos (2 * m * x) < 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hπ := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)] at h2
  rw [← cos_mul_abs]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

private theorem cos_pos (hm : 0 < m) (h1 : |x| < Real.pi / (4 * m)) : 0 < Real.cos (2 * m * x) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h0 := abs_nonneg x
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [← cos_mul_abs]
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by linarith⟩

private theorem mul_sin_neg (hm : 0 < m) (h1 : 7 * Real.pi / (12 * m) ≤ |x|)
    (h2 : |x| ≤ 2 * Real.pi / (3 * m)) :
    Real.sin x * Real.sin (2 * m * x) < 0 ∧ 1 / 2 ≤ |Real.sin (2 * m * x)| := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hπ := Real.pi_pos
  have h3 : |x| < Real.pi := h2.trans_lt <| by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  rw [div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)] at h2
  have h0 : 0 < |x| := by
    by_contra h
    nlinarith [abs_nonneg x]
  have h4 : Real.sin (2 * m * |x|) ≤ -(1 / 2) := by
    have e : Real.sin (2 * m * |x|) = -Real.sin (2 * m * |x| - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [e, ← Real.sin_pi_div_six, neg_le_neg_iff]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h5 : 0 < Real.sin |x| := Real.sin_pos_of_pos_of_lt_pi h0 h3
  constructor
  · rcases abs_choice x with h | h <;> rw [h] at h4 h5
    · nlinarith
    · simp only [mul_neg, Real.sin_neg] at h4 h5
      nlinarith
  · rw [← abs_sin_mul_abs, abs_of_nonpos (by linarith)]
    linarith

end Angles

/-- Every number is near a multiple of the period. -/
private theorem exists_abs_sub_le (x : ℝ) : ∃ n : ℤ, |x - n * (2 * Real.pi)| ≤ Real.pi := by
  refine ⟨round (x / (2 * Real.pi)), ?_⟩
  have h := abs_sub_round (x / (2 * Real.pi))
  have hπ := Real.pi_pos
  have e : x - round (x / (2 * Real.pi)) * (2 * Real.pi) =
      (x / (2 * Real.pi) - round (x / (2 * Real.pi))) * (2 * Real.pi) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  nlinarith

/-- Constants that leave the interval between `exp (-L / 2)` and `exp (L / 2)` as large as one
likes. -/
private theorem exists_exp {r : ℝ → ℝ} (hr : Continuous r) (hpos : ∀ x, 0 < r x) (b : ℝ) {B₁ : ℝ}
    (hB : 0 < B₁) (B₂ : ℝ) : ∃ L : ℝ, 0 < L ∧ Real.exp (-(L / 2)) < B₁ ∧ B₂ < Real.exp (L / 2) ∧
      ∀ x, |x| ≤ b → r x ∈ Ioo (Real.exp (-(L / 2))) (Real.exp (L / 2)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-b) b) hr.continuousOn
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-b) b)
    (hr.inv₀ fun x => (hpos x).ne').continuousOn
  have h1 : Tendsto (fun L : ℝ => Real.exp (L / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
  obtain ⟨L, h0, h2, h3, h4, h5⟩ := ((eventually_gt_atTop 0).and ((h1.eventually_gt_atTop M).and
    ((h1.eventually_gt_atTop M').and ((h1.eventually_gt_atTop B₂).and
      (h1.eventually_gt_atTop B₁⁻¹))))).exists
  refine ⟨L, h0, ?_, h4, fun x hx => ⟨?_, ?_⟩⟩
  · rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ hB h5
  · rw [Real.exp_neg]
    refine inv_lt_of_inv_lt₀ (hpos x) (lt_of_le_of_lt ?_ h3)
    exact (le_abs_self _).trans (hM' x (abs_le.1 hx))
  · exact (le_abs_self _).trans_lt ((hM x (abs_le.1 hx)).trans_lt h2)

private theorem sub_exp_mul_neg {L u v : ℝ} (hL : 0 < L) (hu : 1 / 2 ≤ |u|)
    (hv : v ∈ Ioo (Real.exp (-(L / 2))) (Real.exp (L / 2))) : (v - Real.exp (L * u)) * u < 0 := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hu
    have : Real.exp (L / 2) ≤ Real.exp (L * u) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith [hv.2]
  · rw [abs_of_nonpos h] at hu
    have : Real.exp (L * u) ≤ Real.exp (-(L / 2)) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith [hv.1]

/-- A strand about the middle of the room, which is the origin. -/
private theorem exists_centred {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : s * s = 1) {r : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (h1 : ∀ x, Real.cos (2 * m * x) ≠ 0 → 0 < s * deriv r x * Real.cos (2 * m * x))
    (h2 : ∀ x, Real.cos (2 * m * x) = 0 → s * deriv (deriv r) x * Real.sin (2 * m * x) < 0) :
    ∃ (R : ℝ → ℝ → ℝ) (B₁ B₂ : ℝ), ContDiff ℝ ∞ (fun x : ℝ × ℝ => R x.1 x.2) ∧
      (∀ t, Function.Periodic (R t) (2 * Real.pi)) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < R t x) ∧
      (∀ x, |x| < 7 * Real.pi / (12 * m) → R 0 x = r x) ∧
      (r (-(Real.pi / (4 * m))) ∈ Ioo B₁ B₂ ∧ r (Real.pi / (4 * m)) ∈ Ioo B₁ B₂) ∧
      ∀ x, |x| ≤ Real.pi →
        (Real.cos (2 * m * x) ≠ 0 → 0 < s * deriv (R 0) x * Real.cos (2 * m * x)) ∧
        (Real.cos (2 * m * x) = 0 → s * deriv (deriv (R 0)) x * Real.sin (2 * m * x) < 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, deriv (R t) x = 0 → R t x ≠ B₁ ∧ R t x ≠ B₂) ∧
        (Real.cos (2 * m * x) = 0 → R 0 x ∈ Icc B₁ B₂ → |x| = Real.pi / (4 * m)) ∧
        (deriv (R 1) x = 0 → R 1 x ∉ Icc B₁ B₂) := by
  have hm0 : 0 < m := by omega
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.2 hm
  have hπ := Real.pi_pos
  obtain ⟨w, hw⟩ : ∃ w, w = Real.pi / (4 * m) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 7 * Real.pi / (12 * m) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * Real.pi / (3 * m) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have ha' : a = 7 / 3 * w := by rw [ha, hw]; field_simp; ring
  have hb' : b = 8 / 3 * w := by rw [hb, hw]; field_simp; ring
  have hwπ : 4 * m * w = Real.pi := by rw [hw]; field_simp
  have hb2 : b < Real.pi / 2 := by nlinarith
  have hab : a < b := by linarith
  rw [← hw, ← ha]
  -- the constants
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (r (-w)) (r w) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = max (r (-w)) (r w) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := hμ ▸ lt_min (hpos _) (hpos _)
  have hμ1 : μ ≤ r (-w) := hμ ▸ min_le_left _ _
  have hμ2 : μ ≤ r w := hμ ▸ min_le_right _ _
  have hν1 : r (-w) ≤ ν := hν ▸ le_max_left _ _
  have hν2 : r w ≤ ν := hν ▸ le_max_right _ _
  obtain ⟨L, hL, hL1, hL2, hLr⟩ := exists_exp hr.continuous hpos b (half_pos hμ0) (ν + μ)
  obtain ⟨p, hp⟩ : ∃ p, p = Real.cos a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.cos b := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.cos_pos_of_mem_Ioo ⟨by linarith, hb2⟩
  have hpq : q < p := by
    rw [hp, hq]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hab
  -- the functions
  obtain ⟨l, hl⟩ : ∃ l : ℝ → ℝ, l = fun x => r (-w) - s * (μ / 4) * Real.sin x := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun x => Real.exp (L * (s * Real.sin (2 * m * x))) := ⟨_, rfl⟩
  have hlB (x : ℝ) : l x ∈ Ioo (μ / 2) (ν + μ) := by
    have h3 : |s * (μ / 4) * Real.sin x| ≤ μ / 4 := by
      have h4 : |s| = 1 := by
        rcases mul_self_eq_one_iff.1 hs with h | h <;> simp [h]
      rw [abs_mul, abs_mul, h4, abs_of_pos (by positivity : 0 < μ / 4), one_mul]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one x)
    have h5 := abs_le.1 h3
    rw [hl]
    exact ⟨by linarith [h5.2], by linarith [h5.1]⟩
  have hls : ContDiff ℝ ∞ l := by
    rw [hl]
    exact contDiff_const.sub (contDiff_const.mul Real.contDiff_sin)
  have hEs : ContDiff ℝ ∞ E := by
    rw [hE]
    exact Real.contDiff_exp.comp (contDiff_const.mul
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have hE' (x : ℝ) : HasDerivAt E (2 * m * L * s * (Real.cos (2 * m * x) * E x)) x := by
    have h3 : HasDerivAt (fun x => L * (s * Real.sin (2 * m * x)))
        (L * (s * (Real.cos (2 * m * x) * (2 * m)))) x := by
      have h4 : HasDerivAt (fun x : ℝ => 2 * m * x) (2 * m) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * m : ℝ)
      exact (((Real.hasDerivAt_sin _).comp x h4).const_mul s).const_mul L
    rw [hE]
    exact ((Real.hasDerivAt_exp _).comp x h3).congr_deriv (by ring)
  have hl' (x : ℝ) : HasDerivAt l (-(s * (μ / 4) * Real.cos x)) x := by
    rw [hl]
    simpa using ((Real.hasDerivAt_sin x).const_mul (s * (μ / 4))).const_sub (r (-w))
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ → ℝ, R = fun t x =>
      (1 - t) * (bump p q x * r (Real.arcsin (Real.sin x))) + t * (bump p q x * l x) +
        (1 - bump p q x) * E x := ⟨_, rfl⟩
  -- the three parts of a period
  have hin (t x : ℝ) (hx : |x| < Real.pi / 2) :
      R t x = bump p q x * ((1 - t) * r x + t * l x) + (1 - bump p q x) * E x := by
    have h3 := abs_lt.1 hx
    simp only [hR, Real.arcsin_sin h3.1.le h3.2.le]
    ring
  have hin' (t x : ℝ) (hx : |x| < Real.pi / 2) : R t =ᶠ[𝓝 x]
      fun x => bump p q x * ((1 - t) * r x + t * l x) + (1 - bump p q x) * E x := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hx] with y hy
    exact hin t y hy
  have hinner (t x : ℝ) (hx : |x| < a) : R t =ᶠ[𝓝 x] fun x => (1 - t) * r x + t * l x := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hx] with y hy
    rw [hin t y (by linarith), bump_eq_one hpq]
    · ring
    · rw [hp, ← Real.cos_abs y]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hy.le
  have houter (t x : ℝ) (hx : b < |x|) (hx' : |x| ≤ Real.pi) : R t =ᶠ[𝓝 x] E := by
    have h3 : Real.cos x < q := by
      rw [hq, ← Real.cos_abs x]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hx' hx
    filter_upwards [Real.continuous_cos.continuousAt.eventually_lt continuousAt_const h3] with y hy
    simp [hR, bump_eq_zero hpq hy.le]
  have hexp (x v : ℝ) (hx : 1 / 2 ≤ |Real.sin (2 * m * x)|)
      (hv : v ∈ Ioo (Real.exp (-(L / 2))) (Real.exp (L / 2))) :
      (v - E x) * (s * Real.sin (2 * m * x)) < 0 := by
    rw [hE]
    refine sub_exp_mul_neg hL ?_ hv
    rcases mul_self_eq_one_iff.1 hs with h | h <;> simpa [h] using hx
  have hE0 (x : ℝ) : 0 < E x := by
    rw [hE]
    exact Real.exp_pos _
  have hconv {t u v A B : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Ioo A B) (hv : v ∈ Ioo A B) :
      (1 - t) * u + t * v ∈ Ioo A B := by
    have := (convex_Ioo A B) hu hv (sub_nonneg.2 ht.2) ht.1 (by ring)
    simpa using this
  have hmiddle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : a ≤ |x|) (hx' : |x| ≤ b) :
      s * deriv (R t) x < 0 := by
    have h3 : |x| < Real.pi / 2 := by linarith
    have h4 := cos_neg hm0 (x := x) (by rw [← hw]; linarith) (by rw [← hb]; exact hx')
    obtain ⟨h5, h6⟩ := mul_sin_neg hm0 (x := x) (by rw [← ha]; exact hx) (by rw [← hb]; exact hx')
    have h7 := hexp x ((1 - t) * r x + t * l x) h6 (hconv ht (hLr x hx')
      ⟨hL1.trans (hlB x).1, (hlB x).2.trans hL2⟩)
    have h8 := h1 x h4.ne
    have h9 := deriv_bump_mul_sin_nonpos (x := x) hpq
    have h10 : HasDerivAt (bump p q) (deriv (bump p q) x) x :=
      (contDiff_bump.differentiable (by simp)).differentiableAt.hasDerivAt
    have h11 : HasDerivAt r (deriv r x) x :=
      (hr.differentiable (by simp)).differentiableAt.hasDerivAt
    have h12 := (h10.mul ((h11.const_mul (1 - t)).add ((hl' x).const_mul t))).add
      ((h10.const_sub 1).mul (hE' x))
    have h13 := (hin' t x h3).deriv_eq.trans h12.deriv
    rw [Pi.add_apply] at h13
    have h14 : s * deriv r x < 0 := by
      by_contra h
      linarith [mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h) h4.le]
    have h15 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo (abs_lt.1 h3)
    have h16 : s * ((1 - t) * r x + t * l x - E x) * deriv (bump p q) x ≤ 0 := by
      by_contra h
      have h17 := mul_neg_of_pos_of_neg (not_le.1 h) h5
      have h18 := mul_nonneg_of_nonpos_of_nonpos h7.le h9
      linarith
    have h17 : (1 - t) * (s * deriv r x) + t * -(μ / 4 * Real.cos x) < 0 := by
      have := (convex_Iio (0 : ℝ)) h14 (neg_lt_zero.2 (by positivity : 0 < μ / 4 * Real.cos x))
        (sub_nonneg.2 ht.2) ht.1 (by ring)
      simpa using this
    have h18 : 2 * m * L * Real.cos (2 * m * x) * E x < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h4) (hE0 x)
    have h19 := (convex_Iio (0 : ℝ)) h17 h18 bump_nonneg (sub_nonneg.2 bump_le_one)
      (add_sub_cancel (bump p q x) 1)
    rw [h13]
    simp only [smul_eq_mul, mem_Iio] at h19
    refine lt_of_eq_of_lt ?_ (add_neg_of_nonpos_of_neg h16 h19)
    linear_combination (-(bump p q x * t * (μ / 4) * Real.cos x) +
      (1 - bump p q x) * (2 * m * L * Real.cos (2 * m * x) * E x)) * hs
  -- the room
  have hroom (x : ℝ) (hx : |x| ≤ w) : r x ∈ Ioo (μ / 2) (ν + μ) := by
    have h3 : MonotoneOn (fun x => s * r x) (Icc (-w) w) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hr.continuous.const_mul s).continuousOn
        ((hr.differentiable (by simp)).const_mul s).differentiableOn fun y hy => ?_
      rw [interior_Icc, mem_Ioo, ← abs_lt] at hy
      rw [deriv_const_mul _ (hr.differentiable (by simp)).differentiableAt]
      have h4 := cos_pos hm0 (x := y) (by rwa [← hw])
      exact ((pos_iff_pos_of_mul_pos (h1 y h4.ne')).2 h4).le
    have h4 := abs_le.1 hx
    have h5 := h3 (left_mem_Icc.2 (by linarith)) h4 h4.1
    have h6 := h3 h4 (right_mem_Icc.2 (by linarith)) h4.2
    rcases mul_self_eq_one_iff.1 hs with h | h <;> subst h <;> constructor <;> simp at h5 h6 <;>
      linarith
  have hslice (x : ℝ) (hx : Real.cos (2 * m * x) = 0) : E x ∉ Icc (μ / 2) (ν + μ) := by
    intro h
    have h3 : 1 / 2 ≤ |Real.sin (2 * m * x)| := by
      have h4 : 1 ≤ |Real.sin (2 * m * x)| := by
        rw [← one_le_sq_iff_one_le_abs, Real.sin_sq, hx]
        norm_num
      linarith
    have h4 := hexp x (μ / 2) h3 ⟨hL1, by linarith⟩
    have h5 := hexp x (ν + μ) h3 ⟨by linarith, hL2⟩
    rcases le_total 0 (s * Real.sin (2 * m * x)) with h6 | h6
    · exact h5.not_ge (mul_nonneg (sub_nonneg.2 h.2) h6)
    · exact h4.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h.1) h6)
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hcos {x : ℝ} (hx : b < |x|) (hx' : |x| ≤ Real.pi) {t : ℝ} (h : deriv (R t) x = 0) :
      Real.cos (2 * m * x) = 0 := by
    rw [(houter t x hx hx').deriv_eq, (hE' x).deriv] at h
    simpa [hm0.ne', hL.ne', hs0, (hE0 x).ne'] using h
  have hsplit (x : ℝ) : |x| < a ∨ (a ≤ |x| ∧ |x| ≤ b) ∨ b < |x| := by
    rcases lt_or_ge |x| a with h | h
    · exact .inl h
    · exact .inr ((le_or_gt |x| b).imp (fun h' => ⟨h, h'⟩) id)
  refine ⟨R, μ / 2, ν + μ, ?_, fun t x => ?_, fun t ht x => ?_, fun x hx => ?_, ⟨?_, ?_⟩,
    fun x hx => ⟨fun h => ?_, fun h => ?_, fun t ht h => ?_, fun h h' => ?_, fun h => ?_⟩⟩
  · rw [hR]
    exact (((contDiff_const.sub contDiff_fst).mul
      ((contDiff_bump_mul hq0 hpq hr).comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_bump.mul hls).comp contDiff_snd))).add
      (((contDiff_const.sub contDiff_bump).mul hEs).comp contDiff_snd)
  · have h3 : Real.sin (2 * m * (x + 2 * Real.pi)) = Real.sin (2 * m * x) := by
      rw [mul_add]
      exact_mod_cast Real.sin_add_nat_mul_two_pi (2 * m * x) (2 * m)
    simp only [hR, hl, hE, Real.sin_add_two_pi, periodic_bump x, h3]
  · have h3 := (convex_Ioi (0 : ℝ)) (hpos (Real.arcsin (Real.sin x)))
      ((half_pos hμ0).trans (hlB x).1) (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h4 := (convex_Ioi (0 : ℝ)) h3 (hE0 x) (bump_nonneg (p := p) (q := q) (x := x))
      (sub_nonneg.2 bump_le_one) (by ring)
    simp only [smul_eq_mul, mem_Ioi] at h4
    rw [hR]
    linarith
  · simpa using (hinner 0 x hx).self_of_nhds
  · exact hroom _ (by rw [abs_neg, abs_of_pos hw0])
  · exact hroom _ (abs_of_pos hw0).le
  · rcases hsplit x with h3 | h3 | h3
    · rw [(hinner 0 x h3).deriv_eq]
      simpa using h1 x h
    · have h4 := cos_neg hm0 (x := x) (by rw [← hw]; linarith) (by rw [← hb]; exact h3.2)
      exact mul_pos_of_neg_of_neg (hmiddle 0 (by simp) x h3.1 h3.2) h4
    · rw [(houter 0 x h3 hx).deriv_eq, (hE' x).deriv]
      have h4 := hE0 x
      have h5 : 0 < 2 * m * L * (Real.cos (2 * m * x) ^ 2 * E x) := by positivity
      linear_combination h5 - (2 * m * L * (Real.cos (2 * m * x) ^ 2 * E x)) * hs
  · rcases hsplit x with h3 | h3 | h3
    · rw [(hinner 0 x h3).deriv.deriv_eq]
      simpa using h2 x h
    · exact ((cos_neg hm0 (x := x) (by rw [← hw]; linarith) (by rw [← hb]; exact h3.2)).ne h).elim
    · have h4 : HasDerivAt (fun x : ℝ => 2 * m * x) (2 * m) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * m : ℝ)
      have h5 := ((((Real.hasDerivAt_cos _).comp x h4).mul (hE' x)).const_mul (2 * m * L * s)).deriv
      have h6 : deriv E = fun x => 2 * m * L * s * (Real.cos (2 * m * x) * E x) :=
        funext fun y => (hE' y).deriv
      have h7 : 0 < 2 * m * L * (2 * m) * (Real.sin (2 * m * x) ^ 2 * E x) := by
        have h8 := Real.sin_sq_add_cos_sq (2 * m * x)
        rw [h, zero_pow two_ne_zero, add_zero] at h8
        rw [h8]
        have h9 := hE0 x
        positivity
      rw [(houter 0 x h3 hx).deriv.deriv_eq, h6]
      refine lt_of_eq_of_lt ?_ (neg_lt_zero.2 h7)
      refine (congrArg (fun y => s * y * Real.sin (2 * m * x)) h5).trans ?_
      simp only [Function.comp_apply, h]
      linear_combination (-(2 * m * L * (2 * m) * (Real.sin (2 * m * x) ^ 2 * E x))) * hs
  · rcases hsplit x with h3 | h3 | h3
    · have h4 : |x| ≤ w := by
        by_contra h4
        have h5 := cos_neg hm0 (x := x) (by rw [← hw]; linarith) (by rw [← hb]; linarith)
        have h6 : s * deriv r x < 0 := by
          by_contra h6
          linarith [mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h6) h5.le, h1 x h5.ne]
        have h7 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo (abs_lt.1 (by linarith))
        have h8 := (convex_Iio (0 : ℝ)) h6 (neg_lt_zero.2 (by positivity : 0 < μ / 4 * Real.cos x))
          (sub_nonneg.2 ht.2) ht.1 (by ring)
        have h9 : HasDerivAt r (deriv r x) x :=
          (hr.differentiable (by simp)).differentiableAt.hasDerivAt
        have h10 : deriv (fun x => (1 - t) * r x + t * l x) x = _ :=
          ((h9.const_mul (1 - t)).add ((hl' x).const_mul t)).deriv
        rw [(hinner t x h3).deriv_eq, h10] at h
        simp only [smul_eq_mul, mem_Iio] at h8
        refine h8.ne ?_
        linear_combination s * h + t * (μ / 4) * Real.cos x * hs
      have h5 := hconv ht (hroom x h4) (hlB x)
      rw [(hinner t x h3).self_of_nhds]
      exact ⟨h5.1.ne', h5.2.ne⟩
    · exact absurd (hmiddle t ht x h3.1 h3.2) (by simp [h])
    · have h4 := hslice x (hcos h3 hx h)
      rw [(houter t x h3 hx).self_of_nhds]
      exact ⟨fun h5 => h4 (h5 ▸ left_mem_Icc.2 (by linarith)),
        fun h5 => h4 (h5 ▸ right_mem_Icc.2 (by linarith))⟩
  · rcases hsplit x with h3 | h3 | h3
    · rcases lt_trichotomy |x| w with h4 | h4 | h4
      · exact ((cos_pos hm0 (x := x) (by rwa [← hw])).ne' h).elim
      · exact h4
      · exact ((cos_neg hm0 (x := x) (by rwa [← hw]) (by rw [← hb]; linarith)).ne h).elim
    · exact ((cos_neg hm0 (x := x) (by rw [← hw]; linarith) (by rw [← hb]; exact h3.2)).ne h).elim
    · rw [(houter 0 x h3 hx).self_of_nhds] at h'
      exact (hslice x h h').elim
  · rcases hsplit x with h3 | h3 | h3
    · have h4 : R 1 =ᶠ[𝓝 x] l := (hinner 1 x h3).trans (.of_eq (funext fun y => by ring))
      rw [h4.deriv_eq, (hl' x).deriv] at h
      have h5 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo (abs_lt.1 (by linarith))
      simp [hs0, hμ0.ne', h5.ne'] at h
    · exact absurd (hmiddle 1 (by simp) x h3.1 h3.2) (by simp [h])
    · rw [(houter 1 x h3 hx).self_of_nhds]
      exact hslice x (hcos h3 hx h)

/-- A height that is the given one in the room and constant elsewhere. -/
private theorem exists_height {m : ℕ} (hm : 2 ≤ m) {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z)
    (h0 : ∀ x, Real.cos (2 * m * x) = 0 → deriv z x = 0) :
    ∃ Z : ℝ → ℝ, ContDiff ℝ ∞ Z ∧ Function.Periodic Z (2 * Real.pi) ∧
      (∀ x, |x| < 7 * Real.pi / (12 * m) → Z x = z x) ∧
      (∀ x, |x| ≤ Real.pi → Real.cos (2 * m * x) = 0 → deriv Z x = 0) ∧
      ∀ x, 0 < Z x + Z (x + Real.pi) := by
  have hm0 : 0 < m := by omega
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.2 hm
  have hπ := Real.pi_pos
  obtain ⟨a, ha⟩ : ∃ a, a = 7 * Real.pi / (12 * m) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * Real.pi / (3 * m) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hab : a < b := by
    rw [ha, hb, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb2 : b < Real.pi / 2 := by
    rw [hb, div_lt_iff₀ (by positivity)]
    nlinarith
  have hq0 : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb2⟩
  have hpq : Real.cos b < Real.cos a :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hab
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(Real.pi / 2)) (Real.pi / 2)) hz.continuous.continuousOn
  obtain ⟨c, hc⟩ := exists_gt (max M 0)
  obtain ⟨hcM, hc0⟩ := max_lt_iff.1 hc
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun x => bump (Real.cos a) (Real.cos b) x *
      z (Real.arcsin (Real.sin x)) + (1 - bump (Real.cos a) (Real.cos b) x) * c := ⟨_, rfl⟩
  have hin (x : ℝ) (hx : |x| < a) : Z x = z x := by
    have h1 := abs_lt.1 hx
    have h2 : bump (Real.cos a) (Real.cos b) x = 1 := bump_eq_one hpq <| by
      rw [← Real.cos_abs x]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hx.le
    simp [hZ, h2, Real.arcsin_sin (x := x) (by linarith) (by linarith)]
  have hout (x : ℝ) (hx : Real.cos x ≤ Real.cos b) : Z x = c := by
    simp [hZ, bump_eq_zero hpq hx]
  refine ⟨Z, ?_, fun x => ?_, ?_, fun x hx h => ?_, fun x => ?_⟩
  · rw [hZ]
    exact (contDiff_bump_mul hq0 hpq hz).add ((contDiff_const.sub contDiff_bump).mul contDiff_const)
  · simp only [hZ, Real.sin_add_two_pi, periodic_bump x]
  · rwa [← ha]
  · rcases lt_or_ge |x| a with h1 | h1
    · have h2 : Z =ᶠ[𝓝 x] z := by
        filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const h1] with y hy
        exact hin y hy
      rw [h2.deriv_eq, h0 x h]
    · have h2 : b < |x| := by
        by_contra h2
        refine (cos_neg hm0 (x := x) (lt_of_lt_of_le ?_ h1) (hb ▸ not_lt.1 h2)).ne h
        rw [ha, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h3 : Real.cos x < Real.cos b := by
        rw [← Real.cos_abs x]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hx h2
      have h4 : Z =ᶠ[𝓝 x] fun _ => c := by
        filter_upwards [Real.continuous_cos.continuousAt.eventually_lt continuousAt_const h3]
          with y hy
        exact hout y hy.le
      rw [h4.deriv_eq, deriv_const]
  · have h1 (y : ℝ) : -c < Z y := by
      have h2 := hM _ (Real.arcsin_mem_Icc (Real.sin y))
      have h3 := (convex_Ioi (-c)) (mem_Ioi.2 ((neg_lt_neg hcM).trans_le (abs_le.1 h2).1))
        (mem_Ioi.2 (by linarith : -c < c))
        (bump_nonneg (p := Real.cos a) (q := Real.cos b) (x := y)) (sub_nonneg.2 bump_le_one)
        (by ring)
      simpa only [hZ, smul_eq_mul, mem_Ioi] using h3
    rcases le_total (Real.cos x) 0 with h2 | h2
    · rw [hout x (by linarith)]
      linarith [h1 (x + Real.pi)]
    · rw [hout (x + Real.pi) (by rw [Real.cos_add_pi]; linarith)]
      linarith [h1 x]

/-- The derivative of a wave vanishes at its extrema. -/
private theorem IsWave.deriv_eq_zero {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ} (h : IsWave m f)
    (hf : ContDiff ℝ ∞ f) {θ : ℝ} (hθ : Real.sin (2 * m * θ) = 0) : deriv f θ = 0 := by
  have h1 : IsLocalMax (fun y => deriv f y * Real.sin (2 * m * y)) θ := .of_forall fun y => by
    simp only [hθ, mul_zero]
    by_cases hy : Real.sin (2 * m * y) = 0
    · simp [hy]
    · exact (h.deriv_mul_neg y hy).le
  have h2 : HasDerivAt (fun x : ℝ => 2 * m * x) (2 * m) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * m : ℝ)
  have h3 : HasDerivAt (deriv f) (deriv (deriv f) θ) θ :=
    ((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp)).differentiableAt.hasDerivAt
  have h4 := h1.hasDerivAt_eq_zero (h3.mul ((Real.hasDerivAt_sin _).comp θ h2))
  have h5 : Real.cos (2 * m * θ) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (2 * m * θ)
    simp [hθ, h] at this
  simpa [hθ, h5, hm.ne'] using h4

/-- A wave and the one half a turn later add up to a wave. -/
private theorem IsWave.add_pi {m : ℕ} {f : ℝ → ℝ} (h : IsWave m f) (hf : ContDiff ℝ ∞ f) :
    IsWave m fun θ => f θ + f (θ + Real.pi) := by
  have h1 (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : deriv (fun θ => g θ + g (θ + Real.pi)) =
      fun θ => deriv g θ + deriv g (θ + Real.pi) := funext fun θ => by
    have h2 : Differentiable ℝ g := hg.differentiable (by simp)
    rw [← deriv_comp_add_const]
    exact deriv_add h2.differentiableAt (h2.comp (differentiable_id.add_const _)).differentiableAt
  have h3 (θ : ℝ) : 2 * m * (θ + Real.pi) = 2 * m * θ + m * (2 * Real.pi) := by ring
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩
  · have h4 := h.deriv_mul_neg (θ + Real.pi) (by rwa [h3, Real.sin_add_nat_mul_two_pi])
    rw [h3, Real.sin_add_nat_mul_two_pi] at h4
    rw [h1 f hf, add_mul]
    exact add_neg (h.deriv_mul_neg θ hθ) h4
  · have h4 := h.deriv_deriv_mul_neg (θ + Real.pi) (by rwa [h3, Real.sin_add_nat_mul_two_pi])
    rw [h3, Real.cos_add_nat_mul_two_pi] at h4
    rw [h1 f hf, h1 _ (contDiff_infty_iff_deriv.1 hf).2, add_mul]
    exact add_neg (h.deriv_deriv_mul_neg θ hθ) h4

/-- **A strand for one room.** Between two neighbouring slices the strand is the given one, and its
radius can be deformed, without critical values `B₁` and `B₂`, until no critical value is left
between `B₁` and `B₂`.  At first only the values at these two slices lie there. -/
theorem exists_window_strand {m : ℕ} (hm : 2 ≤ m) {r z : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hz : ContDiff ℝ ∞ z) (hpos : ∀ θ, 0 < r θ) (hw : IsWave m r)
    (hz0 : ∀ θ, Real.sin (2 * m * θ) = 0 → deriv z θ = 0) (k : ℤ) :
    ∃ (R : ℝ → ℝ → ℝ) (Z : ℝ → ℝ) (B₁ B₂ : ℝ), ContDiff ℝ ∞ (fun x : ℝ × ℝ => R x.1 x.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsConfLoop 1 (fun _ : Fin 1 => R t) fun _ => Z) ∧
      IsSliced m 1 (fun _ : Fin 1 => R 0) (fun _ => Z) ∧ IsWave m (R 0) ∧
      (∀ θ, Real.sin (2 * m * θ) = 0 → Z θ + Z (θ + Real.pi) ≠ 0) ∧
      (∀ᶠ θ in 𝓝ˢ (Icc (k * (Real.pi / (2 * m))) ((k + 1) * (Real.pi / (2 * m)))),
        R 0 θ = r θ ∧ Z θ = z θ) ∧
      r (k * (Real.pi / (2 * m))) ∈ Ioo B₁ B₂ ∧ r ((k + 1) * (Real.pi / (2 * m))) ∈ Ioo B₁ B₂ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, deriv (R t) θ = 0 → R t θ ≠ B₁ ∧ R t θ ≠ B₂) ∧
      (∀ j : ℤ, R 0 (j * (Real.pi / (2 * m))) ∈ Icc B₁ B₂ → ∃ i : ℤ, j = k + 4 * m * i ∨
        j = k + 1 + 4 * m * i) ∧
      ∀ θ, deriv (R 1) θ = 0 → R 1 θ ∉ Icc B₁ B₂ := by
  have hm0 : 0 < m := by omega
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.2 hm
  have hπ := Real.pi_pos
  -- the middle of the room
  obtain ⟨c, hc⟩ : ∃ c, c = k * (Real.pi / (2 * m)) + Real.pi / (4 * m) := ⟨_, rfl⟩
  have hcm : 2 * m * c = k * Real.pi + Real.pi / 2 := by rw [hc]; field_simp; ring
  have hc0 : Real.cos (2 * m * c) = 0 := by
    rw [hcm, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  obtain ⟨s, hs⟩ : ∃ s, s = -Real.sin (2 * m * c) := ⟨_, rfl⟩
  have hs1 : s * s = 1 := by
    have := Real.sin_sq_add_cos_sq (2 * m * c)
    rw [hc0] at this
    rw [hs]
    linarith
  have hsin (x : ℝ) : Real.sin (2 * m * (c + x)) = -(s * Real.cos (2 * m * x)) := by
    rw [mul_add, Real.sin_add, hc0, hs]
    ring
  have hcos (x : ℝ) : Real.cos (2 * m * (c + x)) = s * Real.sin (2 * m * x) := by
    rw [mul_add, Real.cos_add, hc0, hs]
    ring
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  have hd (f : ℝ → ℝ) : deriv (fun x => f (c + x)) = fun x => deriv f (c + x) :=
    funext fun x => deriv_comp_const_add f c x
  obtain ⟨R, B₁, B₂, hR, hRper, hRpos, hRr, hB, hcrit⟩ := exists_centred hm hs1
    (r := fun x => r (c + x)) (hr.comp (contDiff_const.add contDiff_id)) (fun x => hpos _)
    (fun x hx => by
      have h := hw.deriv_mul_neg (c + x) (by rw [hsin]; simp [hs0, hx])
      rw [hsin] at h
      rw [hd]
      linarith)
    (fun x hx => by
      have h := hw.deriv_deriv_mul_neg (c + x) (by rw [hsin]; simp [hx])
      rw [hcos] at h
      rw [hd, hd]
      linarith)
  obtain ⟨Z, hZ, hZper, hZz, hZ0, hZpos⟩ := exists_height hm (z := fun x => z (c + x))
    (hz.comp (contDiff_const.add contDiff_id))
    (fun x hx => by
      rw [hd]
      exact hz0 _ (by rw [hsin]; simp [hx]))
  -- back to one period
  have hper (x : ℝ) : ∃ y, |y| ≤ Real.pi ∧ (∃ n : ℤ, y = x - n * (2 * Real.pi)) ∧
      Real.cos (2 * m * y) = Real.cos (2 * m * x) ∧ Real.sin (2 * m * y) = Real.sin (2 * m * x) ∧
      (∀ t, R t y = R t x ∧ deriv (R t) y = deriv (R t) x ∧
        deriv (deriv (R t)) y = deriv (deriv (R t)) x) ∧ deriv Z y = deriv Z x := by
    obtain ⟨n, hn⟩ := exists_abs_sub_le x
    have h : 2 * m * (x - n * (2 * Real.pi)) = 2 * m * x - (2 * m * n : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    exact ⟨_, hn, ⟨n, rfl⟩, by rw [h, Real.cos_sub_int_mul_two_pi],
      by rw [h, Real.sin_sub_int_mul_two_pi], fun t => ⟨(hRper t).sub_int_mul_eq n,
        (periodic_deriv (hRper t)).sub_int_mul_eq n,
        (periodic_deriv (periodic_deriv (hRper t))).sub_int_mul_eq n⟩,
      (periodic_deriv hZper).sub_int_mul_eq n⟩
  have hsin' {θ : ℝ} : Real.sin (2 * m * θ) = -(s * Real.cos (2 * m * (θ - c))) := by
    rw [← hsin, add_sub_cancel]
  have hd' (f : ℝ → ℝ) : deriv (fun θ => f (θ - c)) = fun θ => deriv f (θ - c) :=
    funext fun θ => deriv_comp_sub_const f c θ
  have hwave : IsWave m fun θ => R 0 (θ - c) := by
    refine ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩ <;> obtain ⟨y, hy, -, e1, e2, e3, -⟩ := hper (θ - c)
    · have h := (hcrit y hy).1 (by rw [e1]; rintro h; simp [hsin', h] at hθ)
      rw [e1, (e3 0).2.1] at h
      rw [hd', hsin']
      linarith
    · have h := (hcrit y hy).2.1 (by simpa [hsin', hs0, e1] using hθ)
      rw [e2, (e3 0).2.2] at h
      rw [hd', hd', ← add_sub_cancel c θ, hcos, add_sub_cancel]
      linarith
  have hsm (t : ℝ) : ContDiff ℝ ∞ fun θ => R t (θ - c) :=
    hR.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
  have hloop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsConfLoop 1 (fun (_ : Fin 1) θ => R t (θ - c)) fun _ θ => Z (θ - c) :=
    { contDiff_r := fun _ => hsm t
      contDiff_z := fun _ => hZ.comp (contDiff_id.sub contDiff_const)
      pos := fun _ θ => hRpos t ht _
      inj := fun _ _ _ _ _ => Subsingleton.elim _ _
      shift_r := fun _ θ => by simp only [add_sub_right_comm, hRper t _]
      shift_z := fun _ θ => by simp only [add_sub_right_comm, hZper _] }
  refine ⟨fun t θ => R t (θ - c), fun θ => Z (θ - c), B₁, B₂,
    hR.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)), hloop,
    { hloop 0 (by simp) with
      deriv_r := fun _ θ h => hwave.deriv_eq_zero hm0 (hsm 0) h
      deriv_z := fun _ θ h => ?_
      general := fun θ _ => ⟨Function.injective_of_subsingleton _,
        fun i j _ h => (h (Subsingleton.elim i j)).elim⟩
      distance := fun i j h => (h (Subsingleton.elim i j)).elim
      width := fun _ _ => hwave.add_pi (hsm 0) }, hwave,
    fun θ _ => ?_, ?_, ?_, ?_, fun t ht θ h => ?_, fun j hj => ?_, fun θ h => ?_⟩
  · obtain ⟨y, hy, -, e1, -, -, e4⟩ := hper (θ - c)
    simp only [hd', ← e4]
    exact hZ0 y hy (by simpa [hsin', hs0, e1] using h)
  · simpa only [add_sub_right_comm] using (hZpos (θ - c)).ne'
  · refine eventually_nhdsSet_iff_exists.2 ⟨{θ | |θ - c| < 7 * Real.pi / (12 * m)},
      isOpen_lt (by fun_prop) continuous_const, fun θ hθ => ?_, fun θ hθ => ?_⟩
    · obtain ⟨w, hw⟩ : ∃ w, w = Real.pi / (4 * m) := ⟨_, rfl⟩
      have h1 : Real.pi / (2 * m) = 2 * w := by rw [hw]; field_simp; norm_num
      have h2 : 7 * Real.pi / (12 * m) = 7 / 3 * w := by rw [hw]; field_simp; norm_num
      have h3 : 0 < w := by rw [hw]; positivity
      rw [h1, mem_Icc] at hθ
      rw [h1, ← hw] at hc
      change |θ - c| < _
      rw [h2, abs_lt]
      constructor <;> linarith
    · have h1 := hRr _ hθ
      have h2 := hZz _ hθ
      rw [add_sub_cancel] at h1 h2
      exact ⟨h1, h2⟩
  · convert hB.1 using 2
    rw [hc]
    ring
  · convert hB.2 using 2
    rw [hc]
    field_simp
    ring
  · obtain ⟨y, hy, -, -, -, e3, -⟩ := hper (θ - c)
    simp only [hd', ← (e3 t).2.1, ← (e3 t).1] at h ⊢
    exact (hcrit y hy).2.2.1 t ht h
  · obtain ⟨y, hy, ⟨n, hn⟩, e1, -, e3, -⟩ := hper (j * (Real.pi / (2 * m)) - c)
    have h1 : Real.cos (2 * m * y) = 0 := by
      have h2 : Real.sin (2 * m * (j * (Real.pi / (2 * m)))) = 0 := by
        rw [← Real.sin_int_mul_pi j]
        congr 1
        field_simp
      simpa [hsin', hs0, e1] using h2
    have h2 := (hcrit y hy).2.2.2.1 h1 (by rwa [(e3 0).1])
    refine ⟨n, ?_⟩
    have h3 : y = (2 * (j - k - 4 * m * n) - 1 : ℤ) * (Real.pi / (4 * m)) := by
      rw [hn, hc]
      push_cast
      field_simp
      ring
    rw [h3, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (4 * m))] at h2
    have h4 : |((2 * (j - k - 4 * m * n) - 1 : ℤ) : ℝ)| = 1 := by
      have h5 : Real.pi / (4 * m) ≠ 0 := by positivity
      exact mul_right_cancel₀ h5 (h2.trans (one_mul _).symm)
    rw [← Int.cast_abs] at h4
    have h5 : |2 * (j - k - 4 * m * n) - 1| = 1 := by exact_mod_cast h4
    rcases abs_eq (by norm_num) |>.1 h5 with h6 | h6
    · right
      linarith
    · left
      linarith
  · obtain ⟨y, hy, -, -, -, e3, -⟩ := hper (θ - c)
    simp only [hd', ← (e3 1).2.1, ← (e3 1).1] at h ⊢
    exact (hcrit y hy).2.2.2.2 h

end KnotContact.Thin
