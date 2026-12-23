/-
Inequalities of the hyperbolic plane behind the gluing of comparison triangles.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# The model inequalities for gluing hyperbolic comparisons

A function on a segment that lies below its hyperbolic interpolation near each point lies below
it everywhere. Points of the hyperbolic plane are written `(p, q, r)` in the hyperboloid, with
the geodesic `v ↦ (cosh v, sinh v, 0)`; the broken path through a point of this geodesic has
`cosh` of its length at most a function that is linear at the best point.

## Main results

* `HypConvex.nonpos_of_midpoint`: the maximum principle for functions below their midpoint means.
* `HypConvex.exists_broken_le`: some broken path through the segment `[0, l]` is below the
  interpolation of the two ends.
-/

open Real Set

namespace HypConvex

/-- A continuous function on `[0, 1]`, nonpositive at both ends, which at each point where it is
positive is at most the mean of its values at some pair of symmetric points, is nonpositive. -/
theorem nonpos_of_midpoint {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (h₀ : g 0 ≤ 0)
    (h₁ : g 1 ≤ 0)
    (hmid : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t →
      ∃ h > 0, t - h ∈ Icc (0 : ℝ) 1 ∧ t + h ∈ Icc (0 : ℝ) 1 ∧ 2 * g t ≤ g (t - h) + g (t + h))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ 0 := by
  by_contra hpos
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hg
  have hS : IsCompact {s ∈ Icc (0 : ℝ) 1 | g s = g m} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (sep_subset _ _)
    exact hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := g m))
  obtain ⟨s, ⟨hs, hsm⟩, hlast⟩ :=
    hS.exists_isMaxOn ⟨m, hm, rfl⟩ continuousOn_id
  have hgs : 0 < g s := hsm ▸ (not_le.1 hpos).trans_le (hmax ht)
  have hs' : s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  obtain ⟨h, hh, hl, hr, hineq⟩ := hmid s hs' hgs
  have e₁ : g (s - h) ≤ g m := hmax hl
  have e₂ : g (s + h) ≤ g m := hmax hr
  have : s + h ≤ s := hlast ⟨hr, by linarith⟩
  linarith

/-- The Cauchy–Schwarz inequality in the tangent plane. -/
theorem neg_mul_add_mul_le_sqrt (a R b r : ℝ) :
    -(a * b) + R * r ≤ √(a ^ 2 + R ^ 2) * √(b ^ 2 + r ^ 2) := by
  rw [← sqrt_mul (by positivity)]
  refine le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a * r + R * b)]

/-- The bound on `cosh` of a broken path through the point `v` of the axis: from `(α, β, R)` by
the linear function `α p + β q + R r`, with equality at a critical point. -/
theorem linear_le_broken (α β R p q r v : ℝ) :
    α * p + β * q + R * r ≤ (α * cosh v + β * sinh v) * (p * cosh v - q * sinh v) +
      √((α * sinh v + β * cosh v) ^ 2 + R ^ 2) * √((p * sinh v - q * cosh v) ^ 2 + r ^ 2) := by
  have h := neg_mul_add_mul_le_sqrt (α * sinh v + β * cosh v) R (p * sinh v - q * cosh v) r
  have e : α * p + β * q = (α * cosh v + β * sinh v) * (p * cosh v - q * sinh v) -
      (α * sinh v + β * cosh v) * (p * sinh v - q * cosh v) := by
    linear_combination (-(α * p + β * q)) * cosh_sq_sub_sinh_sq v
  linarith

/-- At a critical point of the broken path the linear bound is attained. -/
theorem broken_eq_linear {α β R p q r v : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (h : (α * sinh v + β * cosh v) * r + R * (p * sinh v - q * cosh v) = 0) :
    (α * cosh v + β * sinh v) * (p * cosh v - q * sinh v) +
      √((α * sinh v + β * cosh v) ^ 2 + R ^ 2) * √((p * sinh v - q * cosh v) ^ 2 + r ^ 2) =
        α * p + β * q + R * r := by
  set a := α * sinh v + β * cosh v with ha
  set b := p * sinh v - q * cosh v with hb
  have key : √(a ^ 2 + R ^ 2) * √(b ^ 2 + r ^ 2) = -(a * b) + R * r := by
    rw [← sqrt_mul (by positivity), sqrt_eq_iff_eq_sq (by positivity)]
    · linear_combination (a * r + R * b) * h
    · rcases hr.eq_or_lt with rfl | hr'
      · have : b = 0 := by
          rcases mul_eq_zero.1 (show R * b = 0 by linarith) with h0 | h0
          · exact absurd h0 hR.ne'
          · exact h0
        simp [this]
      · refine (mul_nonneg_iff_of_pos_right hr').1 ?_
        have : (-(a * b) + R * r) * r = R * (b ^ 2 + r ^ 2) := by linear_combination (-b) * h
        rw [this]; positivity
  rw [key, ha, hb]
  linear_combination (α * p + β * q) * cosh_sq_sub_sinh_sq v

/-- If `a r + R b < 0` then `a` is at most the first coordinate of the vector of length
`√(a² + R²)` pointing against `b`. -/
theorem le_aligned {a R b r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (h : a * r + R * b < 0) :
    a * √(b ^ 2 + r ^ 2) ≤ -b * √(a ^ 2 + R ^ 2) := by
  set S := √(a ^ 2 + R ^ 2)
  set T := √(b ^ 2 + r ^ 2)
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hT0 : 0 ≤ T := sqrt_nonneg _
  have hS : S ^ 2 = a ^ 2 + R ^ 2 := sq_sqrt (by positivity)
  have hT : T ^ 2 = b ^ 2 + r ^ 2 := sq_sqrt (by positivity)
  rcases le_or_gt a 0 with ha | ha
  · rcases le_or_gt b 0 with hb | hb
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hT0, mul_nonneg (neg_nonneg.2 hb) hS0]
    · have h1 : R * b ≤ -a * r := by linarith
      have h2 : (R * b) ^ 2 ≤ (-a * r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (b * S) ^ 2 ≤ (-a * T) ^ 2 := by
        rw [mul_pow, mul_pow, hS, hT]; nlinarith
      have := (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (neg_nonneg.2 ha) hT0)
        two_ne_zero).1 h3
      linarith
  · have hb : b < 0 := by
      by_contra hb
      nlinarith [mul_nonneg hR.le (not_lt.1 hb), mul_nonneg ha.le hr]
    have h1 : a * r ≤ R * -b := by linarith
    have h2 : (a * r) ^ 2 ≤ (R * -b) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (a * T) ^ 2 ≤ (-b * S) ^ 2 := by
      rw [mul_pow, mul_pow, hS, hT]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (neg_pos.2 hb).le hS0)
      two_ne_zero).1 h3

/-- The vector of length `S` in the direction of `(-b, r)` gives the greatest linear value. -/
theorem aligned_dot {b r : ℝ} (h : 0 < √(b ^ 2 + r ^ 2)) (S : ℝ) :
    -((-b * S / √(b ^ 2 + r ^ 2)) * b) + r * S / √(b ^ 2 + r ^ 2) * r = S * √(b ^ 2 + r ^ 2) ∧
      (-b * S / √(b ^ 2 + r ^ 2)) ^ 2 + (r * S / √(b ^ 2 + r ^ 2)) ^ 2 = S ^ 2 := by
  have h2 : √(b ^ 2 + r ^ 2) ^ 2 = b ^ 2 + r ^ 2 := sq_sqrt (by positivity)
  constructor <;> field_simp <;> rw [h2]

/-- **The model gluing inequality.** For a point `μ (pc, qc, rc) + lam (1, 0, 0)` some broken path
through the axis segment `[0, l]` is at most the same combination of `α` and the value at the
second end of the path through `l`. -/
theorem exists_broken_le {α β R l pc qc rc lam μ : ℝ} (hR : 0 < R) (hl : 0 ≤ l) (hα : 0 ≤ α)
    (hβR : β ^ 2 + R ^ 2 ≤ α ^ 2) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hrc : 0 ≤ rc)
    (hK : 0 ≤ pc * cosh l - qc * sinh l) :
    ∃ v ∈ Icc 0 l,
      (α * cosh v + β * sinh v) * ((lam + μ * pc) * cosh v - μ * qc * sinh v) +
        √((α * sinh v + β * cosh v) ^ 2 + R ^ 2) *
          √(((lam + μ * pc) * sinh v - μ * qc * cosh v) ^ 2 + (μ * rc) ^ 2) ≤
        lam * α + μ * ((α * cosh l + β * sinh l) * (pc * cosh l - qc * sinh l) +
          √((α * sinh l + β * cosh l) ^ 2 + R ^ 2) *
            √((pc * sinh l - qc * cosh l) ^ 2 + rc ^ 2)) := by
  set p := lam + μ * pc with hp
  set q := μ * qc with hq
  set r := μ * rc with hr
  have hr0 : 0 ≤ r := mul_nonneg hμ hrc
  set σ : ℝ → ℝ := fun v => (α * sinh v + β * cosh v) * r + R * (p * sinh v - q * cosh v) with hσ
  have lin : ∀ α' β' R' : ℝ,
      α' * p + β' * q + R' * r = lam * α' + μ * (α' * pc + β' * qc + R' * rc) := fun α' β' R' => by
    rw [hp, hq, hr]; ring
  by_cases h1 : σ l < 0
  · set a := α * sinh l + β * cosh l with ha
    set b := p * sinh l - q * cosh l with hb
    have hab : a * r + R * b < 0 := h1
    have hT : 0 < √(b ^ 2 + r ^ 2) := by
      refine sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h0 => ?_)
      have hb0 : b = 0 := by nlinarith
      have hr1 : r = 0 := by nlinarith
      rw [hb0, hr1] at hab; simp at hab
    set f := α * cosh l + β * sinh l with hf
    set S := √(a ^ 2 + R ^ 2) with hSdef
    set a' := -b * S / √(b ^ 2 + r ^ 2) with ha'
    set R' := r * S / √(b ^ 2 + r ^ 2) with hR'
    obtain ⟨hdot, hnorm⟩ := aligned_dot (b := b) (r := r) hT S
    have haa : a ≤ a' := by
      rw [ha', le_div_iff₀ hT]; exact le_aligned hR hr0 hab
    set α' := f * cosh l - a' * sinh l with hα'
    set β' := -(f * sinh l) + a' * cosh l with hβ'
    have hcs := cosh_sq_sub_sinh_sq l
    have ef : α' * cosh l + β' * sinh l = f := by rw [hα', hβ']; linear_combination f * hcs
    have ea : α' * sinh l + β' * cosh l = a' := by rw [hα', hβ']; linear_combination a' * hcs
    have hle : α' ≤ α := by
      have : α = f * cosh l - a * sinh l := by rw [hf, ha]; linear_combination (-α) * hcs
      rw [hα', this]
      have := mul_le_mul_of_nonneg_right haa (sinh_nonneg_iff.2 hl)
      linarith
    refine ⟨l, ⟨hl, le_rfl⟩, ?_⟩
    have hval : f * (p * cosh l - q * sinh l) + S * √(b ^ 2 + r ^ 2) =
        α' * p + β' * q + R' * r := by
      rw [← hdot, ← ha', ← hR', hα', hβ', hb]; ring
    rw [hval, lin]
    refine add_le_add (mul_le_mul_of_nonneg_left hle hlam) (mul_le_mul_of_nonneg_left ?_ hμ)
    refine (linear_le_broken α' β' R' pc qc rc l).trans (le_of_eq ?_)
    rw [ef, ea, hnorm, hSdef, sq_sqrt (by positivity)]
  by_cases h2 : 0 < σ 0
  · have hab : β * r + R * -q > 0 := by simpa [hσ] using h2
    have hT : 0 < √(q ^ 2 + r ^ 2) := by
      refine sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h0 => ?_)
      have hb0 : q = 0 := by nlinarith
      have hr1 : r = 0 := by nlinarith
      rw [hb0, hr1] at hab; simp at hab
    set S := √(β ^ 2 + R ^ 2) with hSdef
    set β' := q * S / √(q ^ 2 + r ^ 2) with hβ'
    set R' := r * S / √(q ^ 2 + r ^ 2) with hR'
    obtain ⟨hdot, hnorm⟩ := aligned_dot (b := -q) (r := r) (by rwa [neg_sq]) S
    simp only [neg_sq, neg_neg, mul_neg] at hdot hnorm
    rw [← hβ', ← hR'] at hdot hnorm
    have hbb : β' ≤ β := by
      rw [hβ', div_le_iff₀ hT]
      have := le_aligned (a := -β) (b := q) hR hr0 (by linarith)
      rw [neg_sq] at this
      linarith
    have hS2 : S ^ 2 = β ^ 2 + R ^ 2 := sq_sqrt (by positivity)
    have hβα : |β'| ≤ α := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg R']) hα
    have hsl : 0 ≤ sinh l := sinh_nonneg_iff.2 hl
    have hf'0 : 0 ≤ α * cosh l + β' * sinh l := by
      nlinarith [abs_le.1 hβα, sinh_lt_cosh l, mul_nonneg hα (sub_pos.2 (sinh_lt_cosh l)).le]
    have hf' : α * cosh l + β' * sinh l ≤ α * cosh l + β * sinh l := by
      have := mul_le_mul_of_nonneg_right hbb hsl
      linarith
    refine ⟨0, ⟨le_rfl, hl⟩, ?_⟩
    simp only [cosh_zero, sinh_zero, mul_one, mul_zero, add_zero, sub_zero, zero_add, zero_sub,
      neg_sq]
    rw [← hSdef, ← hdot, ← add_assoc, lin α β' R']
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((linear_le_broken α β' R' pc qc rc l).trans ?_) hμ)
    refine add_le_add (mul_le_mul_of_nonneg_right hf' hK)
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (sqrt_nonneg _))
    have key : ∀ x : ℝ, (α * sinh l + x * cosh l) ^ 2 =
        (α * cosh l + x * sinh l) ^ 2 - α ^ 2 + x ^ 2 := fun x => by
      linear_combination (x ^ 2 - α ^ 2) * cosh_sq_sub_sinh_sq l
    rw [key, key]
    linarith [pow_le_pow_left₀ hf'0 hf' 2]
  · obtain ⟨v, hv, hv0⟩ : ∃ v ∈ Icc 0 l, σ v = 0 :=
      intermediate_value_Icc hl (by rw [hσ]; fun_prop) ⟨not_lt.1 h2, not_lt.1 h1⟩
    refine ⟨v, hv, ?_⟩
    rw [broken_eq_linear hR hr0 hv0, lin]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (linear_le_broken α β R pc qc rc l) hμ)

end HypConvex
