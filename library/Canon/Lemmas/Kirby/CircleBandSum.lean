/-
An explicit band sum in Euclidean 3-space: the stadium curve around two coplanar unit circles.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Analysis.EuclideanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The stadium: two coplanar circles joined through a band

The unit circles of the plane `z = 0` with centres `(0, 0, 0)` and `(3, 0, 0)` are the two
components of the standard trivial link.  This file joins them through explicit bands and
describes an explicit smooth closed curve, the stadium, that runs around both circles and crosses
the band twice.

* `Kirby.CircleBand.strip s ψ`: the point that divides in the ratio `s : 1 - s` the segment from
  the point `(-cos ψ, -sin ψ, 0)` of the first circle to the point `(3 + cos ψ, -sin ψ, 0)` of the
  second circle.
* `Kirby.CircleBand.band a`: the strip over the angles `ψ ∈ [π - a, π + a]`, reparametrized by the
  unit square; for `0 < a < π/2` this is a band between the two arcs in which the circles face
  each other.
* `Kirby.CircleBand.curve`: the stadium `θ ↦ strip (step (cos θ)) ((5π/6) sin θ)`, where `step` is
  a smooth function that vanishes on `(-∞, -3/5]` and is `1` on `[3/5, ∞)`.
* `Kirby.CircleBand.knot`: the stadium as a knot.
* `Kirby.CircleBand.lift`: the stadium lifted off the plane where it crosses the band, a curve
  that joins the two circles outside the band.

The stadium follows the first circle while `cos θ ≤ -3/5`, the second circle while `cos θ ≥ 3/5`,
and crosses the band of half-width `π/3` in between, leaving the circles exactly at the four
corners of this band.  The file proves the facts that make the stadium a band sum of the two
circles along the band of half-width `π/3`, and shows that the stadium meets an open edge of the
wider band of half-width `5π/12`.
-/

open scoped ContDiff Manifold
open Real

noncomputable section

namespace Kirby

namespace CircleBand

/-! ### Points of a horizontal unit circle -/

/-- A point lies on the horizontal unit circle with centre `(c, 0, 0)` exactly when it has height
`0` and distance `1` from the centre. -/
theorem mem_range_xyCircle {c : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ Set.range (Knot.xyCircle c) ↔ (x 0 - c) ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0 := by
  rw [Knot.range_xyCircle]
  rfl

/-- The horizontal unit circles with centres `(0, 0, 0)` and `(3, 0, 0)` are disjoint. -/
theorem xyCircle_zero_ne_xyCircle_three (s t : ℝ) : Knot.xyCircle 0 s ≠ Knot.xyCircle 3 t := by
  intro h
  have h0 : 0 + Real.cos s = 3 + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  linarith [Real.cos_le_one s, Real.neg_one_le_cos t]

/-! ### The strip between the two circles -/

/-- The point `(-cos ψ + s (3 + 2 cos ψ), -sin ψ, 0)`.  For `s = 0` it is the point of the unit
circle with centre `(0, 0, 0)` at the angle `ψ + π`, for `s = 1` the point of the unit circle with
centre `(3, 0, 0)` at the angle `-ψ`, and in general it divides the segment between these two
points in the ratio `s : 1 - s`. -/
def strip (s ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.cos ψ + s * (3 + 2 * Real.cos ψ), -Real.sin ψ, 0]

theorem strip_apply_zero (s ψ : ℝ) :
    strip s ψ 0 = -Real.cos ψ + s * (3 + 2 * Real.cos ψ) := rfl

theorem strip_apply_one (s ψ : ℝ) : strip s ψ 1 = -Real.sin ψ := rfl

/-- The edge `s = 0` of the strip runs along the unit circle with centre `(0, 0, 0)`. -/
theorem strip_zero (ψ : ℝ) : strip 0 ψ = Knot.xyCircle 0 (ψ + π) := by
  ext i
  fin_cases i
  · change -Real.cos ψ + 0 * (3 + 2 * Real.cos ψ) = 0 + Real.cos (ψ + π)
    rw [Real.cos_add_pi]
    ring
  · change -Real.sin ψ = Real.sin (ψ + π)
    rw [Real.sin_add_pi]
  · rfl

/-- The edge `s = 1` of the strip runs along the unit circle with centre `(3, 0, 0)`. -/
theorem strip_one (ψ : ℝ) : strip 1 ψ = Knot.xyCircle 3 (-ψ) := by
  ext i
  fin_cases i
  · change -Real.cos ψ + 1 * (3 + 2 * Real.cos ψ) = 3 + Real.cos (-ψ)
    rw [Real.cos_neg]
    ring
  · change -Real.sin ψ = Real.sin (-ψ)
    rw [Real.sin_neg]
  · rfl

/-- The strip has period `2π` in the angle. -/
theorem strip_add_two_pi (s ψ : ℝ) : strip s (ψ + 2 * π) = strip s ψ := by
  simp only [strip, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Over the angles with `cos ψ ≤ 0`, a point of the strip with `s ≥ 0` lies on the first circle
only for `s = 0`. -/
theorem strip_mem_range_xyCircle_zero_iff {s ψ : ℝ} (hs : 0 ≤ s) (hψ : Real.cos ψ ≤ 0) :
    strip s ψ ∈ Set.range (Knot.xyCircle 0) ↔ s = 0 := by
  constructor
  · intro h
    obtain ⟨h1, -⟩ := mem_range_xyCircle.1 h
    rw [strip_apply_zero, strip_apply_one] at h1
    have h2 := Real.cos_sq_add_sin_sq ψ
    have h3 : s * (3 + 2 * Real.cos ψ) * (s * (3 + 2 * Real.cos ψ) - 2 * Real.cos ψ) = 0 := by
      nlinarith
    have h4 : 0 < 3 + 2 * Real.cos ψ := by linarith [Real.neg_one_le_cos ψ]
    by_contra hne
    have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hne)
    have h5 : 0 < s * (3 + 2 * Real.cos ψ) := mul_pos hs' h4
    have h6 : 0 < s * (3 + 2 * Real.cos ψ) - 2 * Real.cos ψ := by linarith
    exact (mul_pos h5 h6).ne' h3
  · rintro rfl
    rw [strip_zero]
    exact Set.mem_range_self _

/-- Over the angles with `cos ψ ≤ 0`, a point of the strip with `s ≤ 1` lies on the second circle
only for `s = 1`. -/
theorem strip_mem_range_xyCircle_three_iff {s ψ : ℝ} (hs : s ≤ 1) (hψ : Real.cos ψ ≤ 0) :
    strip s ψ ∈ Set.range (Knot.xyCircle 3) ↔ s = 1 := by
  constructor
  · intro h
    obtain ⟨h1, -⟩ := mem_range_xyCircle.1 h
    rw [strip_apply_zero, strip_apply_one] at h1
    have h2 := Real.cos_sq_add_sin_sq ψ
    have h3 : (1 - s) * (3 + 2 * Real.cos ψ) *
        ((1 - s) * (3 + 2 * Real.cos ψ) - 2 * Real.cos ψ) = 0 := by
      nlinarith
    have h4 : 0 < 3 + 2 * Real.cos ψ := by linarith [Real.neg_one_le_cos ψ]
    by_contra hne
    have hs' : 0 < 1 - s := by
      have : s < 1 := lt_of_le_of_ne hs hne
      linarith
    have h5 : 0 < (1 - s) * (3 + 2 * Real.cos ψ) := mul_pos hs' h4
    have h6 : 0 < (1 - s) * (3 + 2 * Real.cos ψ) - 2 * Real.cos ψ := by linarith
    exact (mul_pos h5 h6).ne' h3
  · rintro rfl
    rw [strip_one]
    exact Set.mem_range_self _

/-- On the angles between `π/2` and `3π/2` the strip is injective. -/
theorem strip_injective {s s' ψ ψ' : ℝ} (hψ : ψ ∈ Set.Icc (π / 2) (3 * π / 2))
    (hψ' : ψ' ∈ Set.Icc (π / 2) (3 * π / 2)) (h : strip s ψ = strip s' ψ') : s = s' ∧ ψ = ψ' := by
  have h0 : -Real.cos ψ + s * (3 + 2 * Real.cos ψ) = -Real.cos ψ' + s' * (3 + 2 * Real.cos ψ') :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : -Real.sin ψ = -Real.sin ψ' := congrFun (congrArg WithLp.ofLp h) 1
  have e : ψ = ψ' := by
    have h2 : Real.sin (ψ - π) = Real.sin (ψ' - π) := by
      rw [Real.sin_sub_pi, Real.sin_sub_pi]
      exact h1
    have h3 := Real.injOn_sin (show ψ - π ∈ Set.Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [hψ.1], by linarith [hψ.2]⟩) (show ψ' - π ∈ Set.Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [hψ'.1], by linarith [hψ'.2]⟩) h2
    linarith
  subst e
  refine ⟨?_, rfl⟩
  have h4 : 0 < 3 + 2 * Real.cos ψ := by linarith [Real.neg_one_le_cos ψ]
  have h5 : (s - s') * (3 + 2 * Real.cos ψ) = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · linarith
  · exact absurd h6 h4.ne'

/-! ### Bands in the strip -/

/-- The part of the strip over the angles `ψ ∈ [π - a, π + a]`, parametrized by the unit square:
`band a (s, t) = strip s (π + a (2 t - 1))`.  For `0 < a < π/2` this is a band from the first
circle to the second. -/
def band (a : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  strip p.1 (π + a * (2 * p.2 - 1))

theorem band_apply_zero (a : ℝ) (p : ℝ × ℝ) :
    band a p 0 = Real.cos (a * (2 * p.2 - 1)) + p.1 * (3 - 2 * Real.cos (a * (2 * p.2 - 1))) := by
  change -Real.cos (π + a * (2 * p.2 - 1)) + p.1 * (3 + 2 * Real.cos (π + a * (2 * p.2 - 1))) = _
  rw [add_comm π, Real.cos_add_pi]
  ring

theorem band_apply_one (a : ℝ) (p : ℝ × ℝ) : band a p 1 = Real.sin (a * (2 * p.2 - 1)) := by
  change -Real.sin (π + a * (2 * p.2 - 1)) = _
  rw [add_comm π, Real.sin_add_pi]
  ring

/-- The band in coordinates: `band a (s, t)` divides the segment from the point of the first
circle at the angle `a (2 t - 1)` to the point of the second circle at the angle
`π - a (2 t - 1)` in the ratio `s : 1 - s`. -/
theorem band_eq (a : ℝ) (p : ℝ × ℝ) :
    band a p = !₂[Real.cos (a * (2 * p.2 - 1)) + p.1 * (3 - 2 * Real.cos (a * (2 * p.2 - 1))),
      Real.sin (a * (2 * p.2 - 1)), 0] := by
  ext i
  fin_cases i
  · exact band_apply_zero a p
  · exact band_apply_one a p
  · rfl

/-- The band is a smooth map of the plane. -/
theorem contDiff_band (a : ℝ) : ContDiff ℝ ∞ (band a) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      -Real.cos (π + a * (2 * p.2 - 1)) + p.1 * (3 + 2 * Real.cos (π + a * (2 * p.2 - 1)))
    fun_prop
  · change ContDiff ℝ ∞ fun p : ℝ × ℝ => -Real.sin (π + a * (2 * p.2 - 1))
    fun_prop
  · exact contDiff_const

/-- The angles of a band of half-width `a ≤ π/2` lie between `π/2` and `3π/2`. -/
theorem bandAngle_mem {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π / 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    π + a * (2 * t - 1) ∈ Set.Icc (π / 2) (3 * π / 2) := by
  have h1 : -a ≤ a * (2 * t - 1) := by nlinarith [ht.1, ht.2]
  have h2 : a * (2 * t - 1) ≤ a := by nlinarith [ht.1, ht.2]
  constructor <;> linarith

/-- The cosine is negative on the angles of a band of half-width `a < π/2`. -/
theorem cos_bandAngle_neg {a t : ℝ} (ha : 0 ≤ a) (ha' : a < π / 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.cos (π + a * (2 * t - 1)) < 0 := by
  have h1 : -a ≤ a * (2 * t - 1) := by nlinarith [ht.1, ht.2]
  have h2 : a * (2 * t - 1) ≤ a := by nlinarith [ht.1, ht.2]
  rw [add_comm π, Real.cos_add_pi, neg_lt_zero]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- A band of half-width `a ∈ (0, π/2)` is injective on the closed unit square. -/
theorem injOn_band {a : ℝ} (ha : 0 < a) (ha' : a < π / 2) :
    Set.InjOn (band a) (Set.Icc (0 : ℝ × ℝ) 1) := by
  intro p hp q hq h
  have hp2 : p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.2, hp.2.2⟩
  have hq2 : q.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.2, hq.2.2⟩
  obtain ⟨h1, h2⟩ := strip_injective (bandAngle_mem ha.le ha'.le hp2)
    (bandAngle_mem ha.le ha'.le hq2) h
  refine Prod.ext h1 ?_
  have h3 : a * (2 * p.2 - 1) = a * (2 * q.2 - 1) := by linarith
  have h4 := mul_left_cancel₀ ha.ne' h3
  linarith

/-- A point of a band of half-width `a ∈ (0, π/2)` over the unit square lies on the first circle
exactly when it is on the edge `s = 0`. -/
theorem band_mem_range_xyCircle_zero_iff {a : ℝ} (ha : 0 < a) (ha' : a < π / 2) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) : band a p ∈ Set.range (Knot.xyCircle 0) ↔ p.1 = 0 :=
  strip_mem_range_xyCircle_zero_iff hp.1.1 (cos_bandAngle_neg ha.le ha' ⟨hp.1.2, hp.2.2⟩).le

/-- A point of a band of half-width `a ∈ (0, π/2)` over the unit square lies on the second circle
exactly when it is on the edge `s = 1`. -/
theorem band_mem_range_xyCircle_three_iff {a : ℝ} (ha : 0 < a) (ha' : a < π / 2) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) : band a p ∈ Set.range (Knot.xyCircle 3) ↔ p.1 = 1 :=
  strip_mem_range_xyCircle_three_iff hp.2.1 (cos_bandAngle_neg ha.le ha' ⟨hp.1.2, hp.2.2⟩).le

/-- A left inverse of the band near the unit square, read off from the coordinates of a point. -/
def unband (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  ((x 0 - Real.sqrt (1 - x 1 ^ 2)) / (3 - 2 * Real.sqrt (1 - x 1 ^ 2)),
    (Real.arcsin (x 1) / a + 1) / 2)

theorem unband_band {a : ℝ} (ha : a ≠ 0) {p : ℝ × ℝ} (h1 : -(π / 2) ≤ a * (2 * p.2 - 1))
    (h2 : a * (2 * p.2 - 1) ≤ π / 2) : unband a (band a p) = p := by
  have hc : Real.sqrt (1 - Real.sin (a * (2 * p.2 - 1)) ^ 2) = Real.cos (a * (2 * p.2 - 1)) :=
    (Real.cos_eq_sqrt_one_sub_sin_sq h1 h2).symm
  have hd : 3 - 2 * Real.cos (a * (2 * p.2 - 1)) ≠ 0 := by
    linarith [Real.cos_le_one (a * (2 * p.2 - 1))]
  refine Prod.ext ?_ ?_
  · change (band a p 0 - Real.sqrt (1 - band a p 1 ^ 2)) /
      (3 - 2 * Real.sqrt (1 - band a p 1 ^ 2)) = p.1
    rw [band_apply_zero, band_apply_one, hc]
    field_simp
    ring
  · change (Real.arcsin (band a p 1) / a + 1) / 2 = p.2
    rw [band_apply_one, Real.arcsin_sin h1 h2]
    field_simp
    ring

theorem differentiableAt_unband (a : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 1 ^ 2 < 1) :
    DifferentiableAt ℝ (unband a) x := by
  have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 0) x :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 1) x :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
  have hq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => 1 - y 1 ^ 2) x :=
    (differentiableAt_const _).sub (h1.pow 2)
  have hs : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => Real.sqrt (1 - y 1 ^ 2)) x :=
    hq.sqrt (by linarith)
  have hd : 3 - 2 * Real.sqrt (1 - x 1 ^ 2) ≠ 0 := by
    have : Real.sqrt (1 - x 1 ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (x 1)])
    linarith
  have ha : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => Real.arcsin (y 1)) x := by
    have hne : x 1 ≠ -1 ∧ x 1 ≠ 1 := by
      constructor <;> intro h <;> rw [h] at hx <;> norm_num at hx
    exact DifferentiableAt.comp (g := Real.arcsin) x (Real.differentiableAt_arcsin.2 hne) h1
  have hden : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      3 - 2 * Real.sqrt (1 - y 1 ^ 2)) x := (differentiableAt_const _).sub (hs.const_mul (2 : ℝ))
  have hfst : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      (y 0 - Real.sqrt (1 - y 1 ^ 2)) / (3 - 2 * Real.sqrt (1 - y 1 ^ 2))) x := by
    simp only [div_eq_mul_inv]
    exact (h0.sub hs).mul (hden.inv hd)
  have hsnd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      (Real.arcsin (y 1) / a + 1) / 2) x := by
    simp only [div_eq_mul_inv]
    exact ((ha.mul_const a⁻¹).add_const 1).mul_const 2⁻¹
  exact hfst.prodMk hsnd

/-- The differential of a band of half-width `a ∈ (0, π/2)` is injective at every point of the
closed unit square. -/
theorem fderiv_band_injective {a : ℝ} (ha : 0 < a) (ha' : a < π / 2) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) : Function.Injective (fderiv ℝ (band a) p) := by
  have hp2 : p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.2, hp.2.2⟩
  have h1 : -a ≤ a * (2 * p.2 - 1) := by nlinarith [hp2.1, hp2.2]
  have h2 : a * (2 * p.2 - 1) ≤ a := by nlinarith [hp2.1, hp2.2]
  have hx : band a p 1 ^ 2 < 1 := by
    rw [band_apply_one]
    have hc : 0 < Real.cos (a * (2 * p.2 - 1)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    nlinarith [Real.sin_sq_add_cos_sq (a * (2 * p.2 - 1))]
  have hg := differentiableAt_unband a hx
  have hf : DifferentiableAt ℝ (band a) p := (contDiff_band a).differentiable (by simp) p
  have hev : (unband a ∘ band a) =ᶠ[nhds p] id := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ => a * (2 * q.2 - 1)) p := by fun_prop
    have hmem : Set.Ioo (-(π / 2)) (π / 2) ∈ nhds (a * (2 * p.2 - 1)) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hcont.eventually hmem] with q hq
    exact unband_band ha.ne' hq.1.le hq.2.le
  have hcomp : (fderiv ℝ (unband a) (band a p)).comp (fderiv ℝ (band a) p) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← fderiv_comp p hg hf, hev.fderiv_eq, fderiv_id]
  intro v w hvw
  have hv := congrArg (fun φ : ℝ × ℝ →L[ℝ] ℝ × ℝ => φ v) hcomp
  have hw := congrArg (fun φ : ℝ × ℝ →L[ℝ] ℝ × ℝ => φ w) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [← hv, ← hw, hvw]

/-! ### The step function -/

/-- A smooth step: `0` on `(-∞, -3/5]`, `1` on `[3/5, ∞)`, strictly increasing in between. -/
def step (x : ℝ) : ℝ := Real.smoothTransition ((5 * x + 3) / 6)

theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem step_of_le {x : ℝ} (h : x ≤ -3 / 5) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_ge {x : ℝ} (h : 3 / 5 ≤ x) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem step_nonneg (x : ℝ) : 0 ≤ step x := Real.smoothTransition.nonneg _

theorem step_le_one (x : ℝ) : step x ≤ 1 := Real.smoothTransition.le_one _

theorem step_pos {x : ℝ} (h : -3 / 5 < x) : 0 < step x :=
  Real.smoothTransition.pos_of_pos (by linarith)

theorem step_lt_one {x : ℝ} (h : x < 3 / 5) : step x < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)

/-- The step function is injective on `[-3/5, 3/5]`. -/
theorem step_injOn {x y : ℝ} (hx : x ∈ Set.Icc (-3 / 5 : ℝ) (3 / 5))
    (hy : y ∈ Set.Icc (-3 / 5 : ℝ) (3 / 5)) (h : step x = step y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (Real.smoothTransition_lt_of_lt (by linarith [hx.1]) (by linarith [hy.2])
      (by linarith)).ne
  · exact hxy
  · exact absurd h (Real.smoothTransition_lt_of_lt (by linarith [hy.1]) (by linarith [hx.2])
      (by linarith)).ne'

/-- At `0` the step function has slope `5/3`. -/
theorem hasDerivAt_step_zero : HasDerivAt step (5 / 3) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (5 * x + 3) / 6) (5 / 6) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 5).add_const 3).div_const 6
    simpa using this
  have h2 : HasDerivAt Real.smoothTransition 2 ((5 * (0 : ℝ) + 3) / 6) := by
    have e : (5 * (0 : ℝ) + 3) / 6 = 1 / 2 := by norm_num
    rw [e]
    exact Real.smoothTransition_hasDerivAt_half
  have h3 := h2.comp (0 : ℝ) h1
  have e : (2 : ℝ) * (5 / 6) = 5 / 3 := by norm_num
  rw [e] at h3
  exact h3

/-! ### The stadium curve -/

/-- The stadium: `θ ↦ strip (step (cos θ)) ((5π/6) sin θ)`. -/
def curve (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  strip (step (Real.cos θ)) (5 * π / 6 * Real.sin θ)

/-- The stadium in coordinates. -/
theorem curve_eq (θ : ℝ) :
    curve θ = !₂[-Real.cos (5 * π / 6 * Real.sin θ) +
        Real.smoothTransition ((5 * Real.cos θ + 3) / 6) *
          (3 + 2 * Real.cos (5 * π / 6 * Real.sin θ)),
      -Real.sin (5 * π / 6 * Real.sin θ), 0] := rfl

theorem curve_apply_zero (θ : ℝ) :
    curve θ 0 = -Real.cos (5 * π / 6 * Real.sin θ) +
      step (Real.cos θ) * (3 + 2 * Real.cos (5 * π / 6 * Real.sin θ)) := rfl

/-- The stadium is a smooth curve. -/
theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  have hβ : ContDiff ℝ ∞ fun θ : ℝ => 5 * π / 6 * Real.sin θ := by fun_prop
  have hs : ContDiff ℝ ∞ fun θ : ℝ => step (Real.cos θ) := contDiff_step.comp Real.contDiff_cos
  have hc : ContDiff ℝ ∞ fun θ : ℝ => Real.cos (5 * π / 6 * Real.sin θ) :=
    Real.contDiff_cos.comp hβ
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hc.neg.add (hs.mul (contDiff_const.add (contDiff_const.mul hc)))
  · exact (Real.contDiff_sin.comp hβ).neg
  · exact contDiff_const

/-- The stadium has period `2π`. -/
theorem periodic_curve : Function.Periodic curve (2 * π) := by
  intro θ
  simp only [curve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- While `cos θ ≤ -3/5` the stadium runs along the first circle. -/
theorem curve_of_cos_le {θ : ℝ} (h : Real.cos θ ≤ -3 / 5) :
    curve θ = Knot.xyCircle 0 (5 * π / 6 * Real.sin θ + π) := by
  rw [curve, step_of_le h, strip_zero]

/-- While `3/5 ≤ cos θ` the stadium runs along the second circle. -/
theorem curve_of_le_cos {θ : ℝ} (h : 3 / 5 ≤ Real.cos θ) :
    curve θ = Knot.xyCircle 3 (-(5 * π / 6 * Real.sin θ)) := by
  rw [curve, step_of_ge h, strip_one]

/-- The stadium in the coordinates of the band of half-width `π/3`. -/
theorem curve_eq_band (θ : ℝ) :
    curve θ = band (π / 3) (step (Real.cos θ), 5 / 4 * Real.sin θ - 1) := by
  have e : π + π / 3 * (2 * (5 / 4 * Real.sin θ - 1) - 1) = 5 * π / 6 * Real.sin θ := by ring
  rw [band, e, curve]

/-- The stadium in the coordinates of the band of half-width `π/3`, one period lower. -/
theorem curve_eq_band' (θ : ℝ) :
    curve θ = band (π / 3) (step (Real.cos θ), 5 / 4 * Real.sin θ + 2) := by
  have e : π + π / 3 * (2 * (5 / 4 * Real.sin θ + 2) - 1) = 5 * π / 6 * Real.sin θ + 2 * π := by
    ring
  rw [band, e, strip_add_two_pi, curve]

/-- Every parameter of the stadium is of one of four kinds: on the first circle, on the second
circle, on the upper crossing of the band, or on the lower crossing. -/
theorem cases_parameter (θ : ℝ) :
    Real.cos θ ≤ -3 / 5 ∨ 3 / 5 ≤ Real.cos θ ∨
      (-3 / 5 < Real.cos θ ∧ Real.cos θ < 3 / 5 ∧ 4 / 5 < Real.sin θ) ∨
      (-3 / 5 < Real.cos θ ∧ Real.cos θ < 3 / 5 ∧ Real.sin θ < -4 / 5) := by
  rcases le_or_gt (Real.cos θ) (-3 / 5) with h1 | h1
  · exact Or.inl h1
  rcases le_or_gt (3 / 5) (Real.cos θ) with h2 | h2
  · exact Or.inr (Or.inl h2)
  have h3 := Real.sin_sq_add_cos_sq θ
  rcases le_or_gt 0 (Real.sin θ) with h4 | h4
  · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, ?_⟩))
    nlinarith
  · refine Or.inr (Or.inr (Or.inr ⟨h1, h2, ?_⟩))
    nlinarith

/-- On the upper crossing the band coordinates of the stadium lie in the unit square, strictly
between the two edges that lie on the circles. -/
theorem top_mem {θ : ℝ} (h1 : -3 / 5 < Real.cos θ) (h2 : Real.cos θ < 3 / 5)
    (h3 : 4 / 5 < Real.sin θ) :
    ((step (Real.cos θ), 5 / 4 * Real.sin θ - 1) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 ∧
      0 < step (Real.cos θ) ∧ step (Real.cos θ) < 1 ∧
        5 / 4 * Real.sin θ - 1 ∈ Set.Ioc (0 : ℝ) (1 / 4) := by
  have hs := Real.sin_le_one θ
  refine ⟨⟨⟨step_nonneg _, ?_⟩, ⟨step_le_one _, ?_⟩⟩, step_pos h1, step_lt_one h2, ⟨?_, ?_⟩⟩
  · change (0 : ℝ) ≤ 5 / 4 * Real.sin θ - 1
    linarith
  · change 5 / 4 * Real.sin θ - 1 ≤ (1 : ℝ)
    linarith
  · linarith
  · linarith

/-- On the lower crossing the band coordinates of the stadium lie in the unit square, strictly
between the two edges that lie on the circles. -/
theorem bottom_mem {θ : ℝ} (h1 : -3 / 5 < Real.cos θ) (h2 : Real.cos θ < 3 / 5)
    (h3 : Real.sin θ < -4 / 5) :
    ((step (Real.cos θ), 5 / 4 * Real.sin θ + 2) : ℝ × ℝ) ∈ Set.Icc (0 : ℝ × ℝ) 1 ∧
      0 < step (Real.cos θ) ∧ step (Real.cos θ) < 1 ∧
        5 / 4 * Real.sin θ + 2 ∈ Set.Ico (3 / 4 : ℝ) 1 := by
  have hs := Real.neg_one_le_sin θ
  refine ⟨⟨⟨step_nonneg _, ?_⟩, ⟨step_le_one _, ?_⟩⟩, step_pos h1, step_lt_one h2, ⟨?_, ?_⟩⟩
  · change (0 : ℝ) ≤ 5 / 4 * Real.sin θ + 2
    linarith
  · change 5 / 4 * Real.sin θ + 2 ≤ (1 : ℝ)
    linarith
  · linarith
  · linarith

/-! ### Cosines of the angles of the stadium -/

theorem cos_two_pi_div_three : Real.cos (2 * π / 3) = -1 / 2 := by
  have e : 2 * π / 3 = π - π / 3 := by ring
  rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

theorem neg_half_le_cos {β : ℝ} (h : |β| ≤ 2 * π / 3) : -1 / 2 ≤ Real.cos β := by
  rw [← Real.cos_abs β, ← cos_two_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg β) (by linarith [Real.pi_pos]) h

theorem cos_le_neg_half {β : ℝ} (h : 2 * π / 3 ≤ |β|) (h' : |β| ≤ π) : Real.cos β ≤ -1 / 2 := by
  rw [← Real.cos_abs β, ← cos_two_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h' h

theorem half_lt_cos {φ : ℝ} (h : |φ| < π / 3) : 1 / 2 < Real.cos φ := by
  rw [← Real.cos_abs φ, ← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg φ) (by linarith [Real.pi_pos]) h

/-- On the two circles the angle of the stadium is at most `2π/3` in absolute value. -/
theorem abs_angle_le {θ : ℝ} (h : 9 / 25 ≤ Real.cos θ ^ 2) :
    |5 * π / 6 * Real.sin θ| ≤ 2 * π / 3 := by
  have h1 : |Real.sin θ| ≤ 4 / 5 := by
    have h2 : Real.sin θ ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have h3 := sq_le_sq.1 h2
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at h3
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * π / 6)]
  nlinarith [Real.pi_pos]

/-- On the two crossings the angle of the stadium is between `2π/3` and `5π/6` in absolute
value, so its cosine is at most `-1/2`. -/
theorem cos_angle_le {θ : ℝ} (h : Real.cos θ ^ 2 ≤ 9 / 25) :
    Real.cos (5 * π / 6 * Real.sin θ) ≤ -1 / 2 := by
  have h1 : 4 / 5 ≤ |Real.sin θ| := by
    have h2 : (4 / 5 : ℝ) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have h3 := sq_le_sq.1 h2
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at h3
  have h4 : |5 * π / 6 * Real.sin θ| = 5 * π / 6 * |Real.sin θ| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * π / 6)]
  apply cos_le_neg_half
  · rw [h4]
    nlinarith [Real.pi_pos]
  · rw [h4]
    nlinarith [Real.pi_pos, Real.abs_sin_le_one θ]

/-! ### The stadium meets the circles along its two sides -/

/-- The stadium is on the first circle exactly while `cos θ ≤ -3/5`. -/
theorem curve_mem_range_xyCircle_zero_iff (θ : ℝ) :
    curve θ ∈ Set.range (Knot.xyCircle 0) ↔ Real.cos θ ≤ -3 / 5 := by
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    rcases le_or_gt (3 / 5) (Real.cos θ) with h2 | h2
    · rw [curve_of_le_cos h2] at h
      obtain ⟨t, ht⟩ := h
      exact xyCircle_zero_ne_xyCircle_three _ _ ht
    · have h3 : Real.cos (5 * π / 6 * Real.sin θ) ≤ 0 := by
        have := cos_angle_le (θ := θ) (by nlinarith)
        linarith
      have h4 := (strip_mem_range_xyCircle_zero_iff (step_nonneg _) h3).1 h
      exact (step_pos hc).ne' h4
  · intro h
    rw [curve_of_cos_le h]
    exact Set.mem_range_self _

/-- The stadium is on the second circle exactly while `3/5 ≤ cos θ`. -/
theorem curve_mem_range_xyCircle_three_iff (θ : ℝ) :
    curve θ ∈ Set.range (Knot.xyCircle 3) ↔ 3 / 5 ≤ Real.cos θ := by
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    rcases le_or_gt (Real.cos θ) (-3 / 5) with h2 | h2
    · rw [curve_of_cos_le h2] at h
      obtain ⟨t, ht⟩ := h
      exact xyCircle_zero_ne_xyCircle_three _ _ ht.symm
    · have h3 : Real.cos (5 * π / 6 * Real.sin θ) ≤ 0 := by
        have := cos_angle_le (θ := θ) (by nlinarith)
        linarith
      have h4 := (strip_mem_range_xyCircle_three_iff (step_le_one _) h3).1 h
      exact (step_lt_one hc).ne h4
  · intro h
    rw [curve_of_le_cos h]
    exact Set.mem_range_self _

/-! ### The stadium is a regular closed curve without double points -/

theorem hasDerivAt_curve_one (θ : ℝ) :
    HasDerivAt (fun θ => curve θ 1)
      (-(Real.cos (5 * π / 6 * Real.sin θ) * (5 * π / 6 * Real.cos θ))) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => 5 * π / 6 * Real.sin θ) (5 * π / 6 * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul _
  exact ((Real.hasDerivAt_sin _).comp θ h1).neg

/-- The velocity of the stadium vanishes nowhere. -/
theorem deriv_curve_ne_zero (θ : ℝ) : deriv curve θ ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ curve θ := contDiff_curve.differentiable (by simp) θ
  have e0 : deriv (fun θ => curve θ 0) θ = 0 := by
    rw [← deriv_euclidean_apply hd 0, h0]
    rfl
  have e1 : deriv (fun θ => curve θ 1) θ = 0 := by
    rw [← deriv_euclidean_apply hd 1, h0]
    rfl
  rw [(hasDerivAt_curve_one θ).deriv] at e1
  have hβ' : HasDerivAt (fun θ : ℝ => 5 * π / 6 * Real.sin θ) (5 * π / 6 * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul _
  have hcosβ : HasDerivAt (fun θ : ℝ => Real.cos (5 * π / 6 * Real.sin θ))
      (-Real.sin (5 * π / 6 * Real.sin θ) * (5 * π / 6 * Real.cos θ)) θ :=
    (Real.hasDerivAt_cos _).comp θ hβ'
  have hsc := Real.sin_sq_add_cos_sq θ
  have hsc' := Real.sin_sq_add_cos_sq (5 * π / 6 * Real.sin θ)
  have hpi : (0 : ℝ) < 5 * π / 6 := by positivity
  rcases lt_or_ge (Real.cos θ) (-3 / 5) with hL | hL
  · -- along the first circle
    have hx : HasDerivAt (fun θ => curve θ 0)
        (-(-Real.sin (5 * π / 6 * Real.sin θ) * (5 * π / 6 * Real.cos θ))) θ := by
      refine hcosβ.neg.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ θ' in nhds θ, Real.cos θ' < -3 / 5 :=
        Real.continuous_cos.continuousAt.eventually (gt_mem_nhds hL)
      filter_upwards [hev] with θ' hθ'
      rw [curve_apply_zero, step_of_le hθ'.le]
      simp
    rw [hx.deriv] at e0
    have hk : 5 * π / 6 * Real.cos θ ≠ 0 := mul_ne_zero hpi.ne' (by linarith)
    have c1 : Real.cos (5 * π / 6 * Real.sin θ) = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 e1) with h | h
      · exact h
      · exact absurd h hk
    have s1 : Real.sin (5 * π / 6 * Real.sin θ) = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 e0) with h | h
      · exact neg_eq_zero.1 h
      · exact absurd h hk
    rw [c1, s1] at hsc'
    norm_num at hsc'
  rcases lt_or_ge (3 / 5) (Real.cos θ) with hR | hR
  · -- along the second circle
    have hx : HasDerivAt (fun θ => curve θ 0)
        (-Real.sin (5 * π / 6 * Real.sin θ) * (5 * π / 6 * Real.cos θ)) θ := by
      refine (hcosβ.const_add 3).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ θ' in nhds θ, 3 / 5 < Real.cos θ' :=
        Real.continuous_cos.continuousAt.eventually (lt_mem_nhds hR)
      filter_upwards [hev] with θ' hθ'
      rw [curve_apply_zero, step_of_ge hθ'.le]
      ring
    rw [hx.deriv] at e0
    have hk : 5 * π / 6 * Real.cos θ ≠ 0 := mul_ne_zero hpi.ne' (by linarith)
    have c1 : Real.cos (5 * π / 6 * Real.sin θ) = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 e1) with h | h
      · exact h
      · exact absurd h hk
    have s1 : Real.sin (5 * π / 6 * Real.sin θ) = 0 := by
      rcases mul_eq_zero.1 e0 with h | h
      · exact neg_eq_zero.1 h
      · exact absurd h hk
    rw [c1, s1] at hsc'
    norm_num at hsc'
  · -- across the band
    have hcβ : Real.cos (5 * π / 6 * Real.sin θ) ≤ -1 / 2 := cos_angle_le (by nlinarith)
    have hc : Real.cos θ = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 e1) with h | h
      · linarith
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hpi.ne'
        · exact h'
    have hstep : HasDerivAt (fun θ : ℝ => step (Real.cos θ)) (5 / 3 * (-Real.sin θ)) θ := by
      have h := hasDerivAt_step_zero
      rw [← hc] at h
      exact h.comp θ (Real.hasDerivAt_cos θ)
    have hx : HasDerivAt (fun θ => curve θ 0)
        (-(-Real.sin (5 * π / 6 * Real.sin θ) * (5 * π / 6 * Real.cos θ)) +
          (5 / 3 * (-Real.sin θ) * (3 + 2 * Real.cos (5 * π / 6 * Real.sin θ)) +
            step (Real.cos θ) *
              (2 * (-Real.sin (5 * π / 6 * Real.sin θ) * (5 * π / 6 * Real.cos θ))))) θ :=
      hcosβ.neg.add (hstep.mul ((hcosβ.const_mul 2).const_add 3))
    rw [hx.deriv, hc] at e0
    simp only [mul_zero, neg_zero, zero_add, add_zero] at e0
    have hs1 : Real.sin θ ^ 2 = 1 := by
      rw [hc] at hsc
      linarith
    have hs2 : Real.sin θ ≠ 0 := by
      intro h
      rw [h] at hs1
      norm_num at hs1
    have h3 : (0 : ℝ) < 3 + 2 * Real.cos (5 * π / 6 * Real.sin θ) := by
      linarith [Real.neg_one_le_cos (5 * π / 6 * Real.sin θ)]
    rcases mul_eq_zero.1 e0 with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · norm_num at h'
      · exact hs2 (neg_eq_zero.1 h')
    · exact h3.ne' h

/-- Two parameters on the same circle side of the stadium with the same image differ by a
multiple of `2π`. -/
theorem eq_of_sin_eq_of_cos_sign {θ θ' : ℝ} (hs : Real.sin θ = Real.sin θ')
    (hc : 0 < Real.cos θ * Real.cos θ') : ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq θ'
  have h3 : (Real.cos θ - Real.cos θ') * (Real.cos θ + Real.cos θ') = 0 := by
    rw [hs] at h1
    nlinarith
  have h4 : Real.cos θ = Real.cos θ' := by
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · have : Real.cos θ' = -Real.cos θ := by linarith
      rw [this] at hc
      nlinarith [sq_nonneg (Real.cos θ)]
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h4 hs

/-- If two angles of absolute value at most `2π/3` differ by a multiple of `2π`, they are
equal. -/
theorem angle_eq_of_sub_eq {β β' : ℝ} (hβ : |β| ≤ 2 * π / 3) (hβ' : |β'| ≤ 2 * π / 3) {k : ℤ}
    (h : β - β' = k * (2 * π)) : β = β' := by
  have h1 := abs_le.1 hβ
  have h2 := abs_le.1 hβ'
  have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hk3 : k < 1 := by exact_mod_cast hk1
  have hk4 : -1 < k := by exact_mod_cast hk2
  have hk : k = 0 := by omega
  rw [hk] at h
  simp at h
  linarith

/-- The stadium is injective modulo its period. -/
theorem curve_injective {θ θ' : ℝ} (h : curve θ = curve θ') : ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  have hpi : (0 : ℝ) < 5 * π / 6 := by positivity
  have ha : (0 : ℝ) < π / 3 := by positivity
  have ha' : π / 3 < π / 2 := by linarith [Real.pi_pos]
  rcases cases_parameter θ with hL | hR | hT | hB
  · have hL' : Real.cos θ' ≤ -3 / 5 :=
      (curve_mem_range_xyCircle_zero_iff θ').1
        (h ▸ (curve_mem_range_xyCircle_zero_iff θ).2 hL)
    rw [curve_of_cos_le hL, curve_of_cos_le hL'] at h
    obtain ⟨k, hk⟩ := Knot.xyCircle_injective h
    have e := angle_eq_of_sub_eq (abs_angle_le (θ := θ) (by nlinarith))
      (abs_angle_le (θ := θ') (by nlinarith)) (k := k) (by linarith)
    exact eq_of_sin_eq_of_cos_sign (mul_left_cancel₀ hpi.ne' e) (by nlinarith)
  · have hR' : 3 / 5 ≤ Real.cos θ' :=
      (curve_mem_range_xyCircle_three_iff θ').1
        (h ▸ (curve_mem_range_xyCircle_three_iff θ).2 hR)
    rw [curve_of_le_cos hR, curve_of_le_cos hR'] at h
    obtain ⟨k, hk⟩ := Knot.xyCircle_injective h
    have e := angle_eq_of_sub_eq (abs_angle_le (θ := θ') (by nlinarith))
      (abs_angle_le (θ := θ) (by nlinarith)) (k := k) (by linarith)
    exact eq_of_sin_eq_of_cos_sign (mul_left_cancel₀ hpi.ne' e).symm (by nlinarith)
  · obtain ⟨h1, h2, h3⟩ := hT
    rcases cases_parameter θ' with hL' | hR' | hT' | hB'
    · exact absurd ((curve_mem_range_xyCircle_zero_iff θ).1
        (h ▸ (curve_mem_range_xyCircle_zero_iff θ').2 hL')) (not_le.2 h1)
    · exact absurd ((curve_mem_range_xyCircle_three_iff θ).1
        (h ▸ (curve_mem_range_xyCircle_three_iff θ').2 hR')) (not_le.2 h2)
    · obtain ⟨h1', h2', h3'⟩ := hT'
      rw [curve_eq_band θ, curve_eq_band θ'] at h
      have e := injOn_band ha ha' (top_mem h1 h2 h3).1 (top_mem h1' h2' h3').1 h
      have e1 : step (Real.cos θ) = step (Real.cos θ') := congrArg Prod.fst e
      have e2 : 5 / 4 * Real.sin θ - 1 = 5 / 4 * Real.sin θ' - 1 := congrArg Prod.snd e
      have e3 := step_injOn ⟨h1.le, h2.le⟩ ⟨h1'.le, h2'.le⟩ e1
      exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e3 (by linarith)
    · obtain ⟨h1', h2', h3'⟩ := hB'
      rw [curve_eq_band θ, curve_eq_band' θ'] at h
      have e := injOn_band ha ha' (top_mem h1 h2 h3).1 (bottom_mem h1' h2' h3').1 h
      have e2 : 5 / 4 * Real.sin θ - 1 = 5 / 4 * Real.sin θ' + 2 := congrArg Prod.snd e
      linarith [Real.sin_le_one θ, Real.neg_one_le_sin θ']
  · obtain ⟨h1, h2, h3⟩ := hB
    rcases cases_parameter θ' with hL' | hR' | hT' | hB'
    · exact absurd ((curve_mem_range_xyCircle_zero_iff θ).1
        (h ▸ (curve_mem_range_xyCircle_zero_iff θ').2 hL')) (not_le.2 h1)
    · exact absurd ((curve_mem_range_xyCircle_three_iff θ).1
        (h ▸ (curve_mem_range_xyCircle_three_iff θ').2 hR')) (not_le.2 h2)
    · obtain ⟨h1', h2', h3'⟩ := hT'
      rw [curve_eq_band' θ, curve_eq_band θ'] at h
      have e := injOn_band ha ha' (bottom_mem h1 h2 h3).1 (top_mem h1' h2' h3').1 h
      have e2 : 5 / 4 * Real.sin θ + 2 = 5 / 4 * Real.sin θ' - 1 := congrArg Prod.snd e
      linarith [Real.sin_le_one θ', Real.neg_one_le_sin θ]
    · obtain ⟨h1', h2', h3'⟩ := hB'
      rw [curve_eq_band' θ, curve_eq_band' θ'] at h
      have e := injOn_band ha ha' (bottom_mem h1 h2 h3).1 (bottom_mem h1' h2' h3').1 h
      have e1 : step (Real.cos θ) = step (Real.cos θ') := congrArg Prod.fst e
      have e2 : 5 / 4 * Real.sin θ + 2 = 5 / 4 * Real.sin θ' + 2 := congrArg Prod.snd e
      have e3 := step_injOn ⟨h1.le, h2.le⟩ ⟨h1'.le, h2'.le⟩ e1
      exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e3 (by linarith)

/-! ### Angles of the points of a circle -/

/-- A point `(c, s)` of the unit circle has an angle `φ` with `|φ| = arccos c`. -/
theorem exists_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, |φ| = Real.arccos c ∧ Real.cos φ = c ∧ Real.sin φ = s := by
  have hc : c ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> nlinarith [sq_nonneg s]
  have h3 : 0 ≤ Real.sin (Real.arccos c) := by
    rw [Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have hs : Real.sin (Real.arccos c) ^ 2 = s ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith [sq_nonneg s])]
    linarith
  rcases le_total 0 s with h1 | h1
  · refine ⟨Real.arccos c, abs_of_nonneg (Real.arccos_nonneg c), Real.cos_arccos hc.1 hc.2, ?_⟩
    nlinarith
  · refine ⟨-Real.arccos c, ?_, ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg (Real.arccos_nonneg c)]
    · rw [Real.cos_neg, Real.cos_arccos hc.1 hc.2]
    · rw [Real.sin_neg]
      nlinarith

/-- Every angle `β` with `|β| ≤ 2π/3` is the angle of the stadium at a parameter on its left
side. -/
theorem exists_left {β : ℝ} (h : |β| ≤ 2 * π / 3) :
    ∃ θ : ℝ, Real.cos θ ≤ -3 / 5 ∧ 5 * π / 6 * Real.sin θ = β := by
  have hpi := Real.pi_pos
  have hv : |β / (5 * π / 6)| ≤ 4 / 5 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * π / 6), div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hsin : Real.sin (Real.arcsin (β / (5 * π / 6))) = β / (5 * π / 6) :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hcos : 3 / 5 ≤ Real.cos (Real.arcsin (β / (5 * π / 6))) := by
    rw [Real.cos_arcsin]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  refine ⟨π - Real.arcsin (β / (5 * π / 6)), ?_, ?_⟩
  · rw [Real.cos_pi_sub]
    linarith
  · rw [Real.sin_pi_sub, hsin]
    field_simp

/-- Every angle `β` with `|β| ≤ 2π/3` is the angle of the stadium at a parameter on its right
side. -/
theorem exists_right {β : ℝ} (h : |β| ≤ 2 * π / 3) :
    ∃ θ : ℝ, 3 / 5 ≤ Real.cos θ ∧ 5 * π / 6 * Real.sin θ = β := by
  have hpi := Real.pi_pos
  have hv : |β / (5 * π / 6)| ≤ 4 / 5 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 5 * π / 6), div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hsin : Real.sin (Real.arcsin (β / (5 * π / 6))) = β / (5 * π / 6) :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hcos : 3 / 5 ≤ Real.cos (Real.arcsin (β / (5 * π / 6))) := by
    rw [Real.cos_arcsin]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  refine ⟨Real.arcsin (β / (5 * π / 6)), hcos, ?_⟩
  rw [hsin]
  field_simp

/-- A point of the horizontal unit circle with centre `(c, 0, 0)` in terms of an angle. -/
theorem eq_xyCircle {c φ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h0 : Real.cos φ = x 0 - c)
    (h1 : Real.sin φ = x 1) (h2 : x 2 = 0) : x = Knot.xyCircle c φ := by
  ext i
  fin_cases i
  · change x 0 = c + Real.cos φ
    linarith
  · exact h1.symm
  · exact h2

/-! ### The stadium as a band sum of the two circles -/

/-- The stadium runs inside the union of the two circles and the band of half-width `π/3`. -/
theorem range_curve_subset :
    Set.range curve ⊆
      Set.range (Knot.xyCircle 0) ∪ band (π / 3) '' Set.Icc 0 1 ∪ Set.range (Knot.xyCircle 3) := by
  rintro x ⟨θ, rfl⟩
  rcases cases_parameter θ with hL | hR | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (Or.inl ((curve_mem_range_xyCircle_zero_iff θ).2 hL))
  · exact Or.inr ((curve_mem_range_xyCircle_three_iff θ).2 hR)
  · exact Or.inl (Or.inr ⟨_, (top_mem h1 h2 h3).1, (curve_eq_band θ).symm⟩)
  · exact Or.inl (Or.inr ⟨_, (bottom_mem h1 h2 h3).1, (curve_eq_band' θ).symm⟩)

/-- The stadium contains the first circle except for the open edge of the band on it. -/
theorem range_xyCircle_zero_diff_subset :
    Set.range (Knot.xyCircle 0) \ band (π / 3) '' {p | p.1 = 0 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} ⊆
      Set.range curve := by
  have hpi := Real.pi_pos
  rintro x ⟨hx, hx'⟩
  obtain ⟨hx1, hx2⟩ := mem_range_xyCircle.1 hx
  rw [sub_zero] at hx1
  obtain ⟨φ, hφ, hc, hs⟩ := exists_angle hx1
  have hxφ : x = Knot.xyCircle 0 φ := eq_xyCircle (by rw [hc, sub_zero]) hs hx2
  have hφπ : |φ| ≤ π := hφ ▸ Real.arccos_le_pi _
  obtain ⟨hφ1, hφ2⟩ := abs_le.1 hφπ
  rcases lt_or_ge (|φ|) (π / 3) with hlt | hge
  · exfalso
    apply hx'
    obtain ⟨hl1, hl2⟩ := abs_lt.1 hlt
    refine ⟨(0, (φ / (π / 3) + 1) / 2), ⟨rfl, ?_, ?_⟩, ?_⟩
    · change 0 < (φ / (π / 3) + 1) / 2
      have : -1 < φ / (π / 3) := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · change (φ / (π / 3) + 1) / 2 < 1
      have : φ / (π / 3) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    · have e : π + π / 3 * (2 * ((φ / (π / 3) + 1) / 2) - 1) = φ + π := by
        field_simp
        ring
      rw [band]
      change strip 0 (π + π / 3 * (2 * ((φ / (π / 3) + 1) / 2) - 1)) = x
      rw [e, strip_zero, hxφ]
      have := Knot.periodic_xyCircle 0 φ
      rw [← this]
      congr 1
      ring
  · rcases le_total 0 φ with h0 | h0
    · rw [abs_of_nonneg h0] at hge
      obtain ⟨θ, hθ, hβ⟩ := exists_left (β := φ - π) (by
        rw [abs_le]
        constructor <;> linarith)
      refine ⟨θ, ?_⟩
      rw [curve_of_cos_le hθ, hβ, hxφ]
      congr 1
      ring
    · rw [abs_of_nonpos h0] at hge
      obtain ⟨θ, hθ, hβ⟩ := exists_left (β := φ + π) (by
        rw [abs_le]
        constructor <;> linarith)
      refine ⟨θ, ?_⟩
      rw [curve_of_cos_le hθ, hβ, hxφ]
      have := Knot.periodic_xyCircle 0 φ
      rw [← this]
      congr 1
      ring

/-- The stadium contains the second circle except for the open edge of the band on it. -/
theorem range_xyCircle_three_diff_subset :
    Set.range (Knot.xyCircle 3) \ band (π / 3) '' {p | p.1 = 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} ⊆
      Set.range curve := by
  have hpi := Real.pi_pos
  rintro x ⟨hx, hx'⟩
  obtain ⟨hx1, hx2⟩ := mem_range_xyCircle.1 hx
  obtain ⟨φ, hφ, hc, hs⟩ := exists_angle hx1
  have hxφ : x = Knot.xyCircle 3 φ := eq_xyCircle hc hs hx2
  have hφπ : |φ| ≤ π := hφ ▸ Real.arccos_le_pi _
  obtain ⟨hφ1, hφ2⟩ := abs_le.1 hφπ
  rcases le_or_gt (|φ|) (2 * π / 3) with hle | hgt
  · obtain ⟨θ, hθ, hβ⟩ := exists_right (β := -φ) (by rwa [abs_neg])
    refine ⟨θ, ?_⟩
    rw [curve_of_le_cos hθ, hβ, hxφ, neg_neg]
  · exfalso
    apply hx'
    rcases le_total 0 φ with h0 | h0
    · rw [abs_of_nonneg h0] at hgt
      refine ⟨(1, ((π - φ) / (π / 3) + 1) / 2), ⟨rfl, ?_, ?_⟩, ?_⟩
      · change 0 < ((π - φ) / (π / 3) + 1) / 2
        have : 0 ≤ (π - φ) / (π / 3) := div_nonneg (by linarith) (by positivity)
        linarith
      · change ((π - φ) / (π / 3) + 1) / 2 < 1
        have : (π - φ) / (π / 3) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
        linarith
      · have e : π + π / 3 * (2 * (((π - φ) / (π / 3) + 1) / 2) - 1) = 2 * π - φ := by
          field_simp
          ring
        rw [band]
        change strip 1 (π + π / 3 * (2 * (((π - φ) / (π / 3) + 1) / 2) - 1)) = x
        rw [e, strip_one, hxφ]
        have := Knot.periodic_xyCircle 3 (-(2 * π - φ))
        rw [← this]
        congr 1
        ring
    · rw [abs_of_nonpos h0] at hgt
      refine ⟨(1, ((-π - φ) / (π / 3) + 1) / 2), ⟨rfl, ?_, ?_⟩, ?_⟩
      · change 0 < ((-π - φ) / (π / 3) + 1) / 2
        have : -1 < (-π - φ) / (π / 3) := by rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      · change ((-π - φ) / (π / 3) + 1) / 2 < 1
        have : (-π - φ) / (π / 3) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
      · have e : π + π / 3 * (2 * (((-π - φ) / (π / 3) + 1) / 2) - 1) = -φ := by
          field_simp
          ring
        rw [band]
        change strip 1 (π + π / 3 * (2 * (((-π - φ) / (π / 3) + 1) / 2) - 1)) = x
        rw [e, strip_one, hxφ, neg_neg]

/-- The stadium avoids the two open edges of the band of half-width `π/3` that lie on the
circles. -/
theorem disjoint_range_curve :
    Disjoint (Set.range curve)
      (band (π / 3) '' {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}) := by
  have hpi := Real.pi_pos
  have ha : (0 : ℝ) < π / 3 := by positivity
  have ha' : π / 3 < π / 2 := by linarith
  rw [Set.disjoint_left]
  rintro x ⟨θ, rfl⟩ ⟨p, ⟨hp1, hp2⟩, hp⟩
  have hu : |π / 3 * (2 * p.2 - 1)| < π / 3 := by
    rw [abs_lt]
    constructor <;> nlinarith [hp2.1, hp2.2]
  have hcu := half_lt_cos hu
  have h0 : band (π / 3) p 0 = curve θ 0 := congrFun (congrArg WithLp.ofLp hp) 0
  rw [band_apply_zero, curve_apply_zero] at h0
  rcases hp1 with hp1 | hp1
  · have hmem : p ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
      ⟨⟨hp1.ge, hp2.1.le⟩, ⟨hp1.le.trans zero_le_one, hp2.2.le⟩⟩
    have hL : Real.cos θ ≤ -3 / 5 := (curve_mem_range_xyCircle_zero_iff θ).1
      (hp ▸ (band_mem_range_xyCircle_zero_iff ha ha' hmem).2 hp1)
    have hβ := neg_half_le_cos (abs_angle_le (θ := θ) (by nlinarith))
    rw [step_of_le hL, hp1] at h0
    linarith
  · have hmem : p ∈ Set.Icc (0 : ℝ × ℝ) 1 :=
      ⟨⟨hp1.symm ▸ zero_le_one, hp2.1.le⟩, ⟨hp1.le, hp2.2.le⟩⟩
    have hR : 3 / 5 ≤ Real.cos θ := (curve_mem_range_xyCircle_three_iff θ).1
      (hp ▸ (band_mem_range_xyCircle_three_iff ha ha' hmem).2 hp1)
    have hβ := neg_half_le_cos (abs_angle_le (θ := θ) (by nlinarith))
    rw [step_of_ge hR, hp1] at h0
    linarith

/-! ### Bands of different widths -/

/-- The point `band a (s, t)` is the point `band a' (s, t')` with
`2 t' - 1 = (a / a') (2 t - 1)`. -/
theorem band_eq_band (a : ℝ) {a' : ℝ} (ha' : a' ≠ 0) (p : ℝ × ℝ) :
    band a p = band a' (p.1, (a / a' * (2 * p.2 - 1) + 1) / 2) := by
  have e : π + a' * (2 * ((a / a' * (2 * p.2 - 1) + 1) / 2) - 1) = π + a * (2 * p.2 - 1) := by
    field_simp
    ring
  rw [band, band, e]

/-- A band is contained in every wider band. -/
theorem image_band_subset {a a' : ℝ} (ha : 0 ≤ a) (haa' : a ≤ a') (ha' : 0 < a') :
    band a '' Set.Icc 0 1 ⊆ band a' '' Set.Icc 0 1 := by
  rintro x ⟨p, hp, rfl⟩
  have hr0 : 0 ≤ a / a' := div_nonneg ha ha'.le
  have hr1 : a / a' ≤ 1 := (div_le_one ha').2 haa'
  have h1 : (0 : ℝ) ≤ p.2 := hp.1.2
  have h2 : p.2 ≤ 1 := hp.2.2
  refine ⟨(p.1, (a / a' * (2 * p.2 - 1) + 1) / 2), ⟨⟨hp.1.1, ?_⟩, ⟨hp.2.1, ?_⟩⟩,
    (band_eq_band a ha'.ne' p).symm⟩
  · change (0 : ℝ) ≤ (a / a' * (2 * p.2 - 1) + 1) / 2
    nlinarith [mul_nonneg hr0 h1]
  · change (a / a' * (2 * p.2 - 1) + 1) / 2 ≤ (1 : ℝ)
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 h2)]

/-- The open edge `s = s₀` of a band is contained in the open edge `s = s₀` of every wider
band. -/
theorem image_band_edge_subset {a a' : ℝ} (ha : 0 ≤ a) (haa' : a ≤ a') (ha' : 0 < a') (s₀ : ℝ) :
    band a '' {p | p.1 = s₀ ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} ⊆
      band a' '' {p | p.1 = s₀ ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
  rintro x ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have hr0 : 0 ≤ a / a' := div_nonneg ha ha'.le
  have hr1 : a / a' ≤ 1 := (div_le_one ha').2 haa'
  refine ⟨(p.1, (a / a' * (2 * p.2 - 1) + 1) / 2), ⟨hp1, ?_, ?_⟩, (band_eq_band a ha'.ne' p).symm⟩
  · change (0 : ℝ) < (a / a' * (2 * p.2 - 1) + 1) / 2
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hp2.2.le),
      mul_pos hp2.1 (by linarith : (0 : ℝ) < 1 + a / a')]
  · change (a / a' * (2 * p.2 - 1) + 1) / 2 < (1 : ℝ)
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) hp2.1.le,
      mul_pos (sub_pos.2 hp2.2) (by linarith : (0 : ℝ) < 1 + a / a')]

/-- A corner of the band of half-width `π/3`, where the stadium leaves the first circle, lies on
the open edge of the band of half-width `5π/12`. -/
theorem band_wide_mem_range_curve : band (5 * π / 12) (0, 1 / 10) ∈ Set.range curve := by
  have hpi := Real.pi_pos
  obtain ⟨θ, hθ, hβ⟩ := exists_left (β := 2 * π / 3) (by rw [abs_of_pos (by positivity)])
  refine ⟨θ, ?_⟩
  have e : π + 5 * π / 12 * (2 * (1 / 10 : ℝ) - 1) = 2 * π / 3 := by ring
  rw [band]
  change curve θ = strip 0 (π + 5 * π / 12 * (2 * (1 / 10 : ℝ) - 1))
  rw [e, curve_of_cos_le hθ, hβ, strip_zero]

/-! ### The band in the language of manifolds -/

theorem contMDiff_band (a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (band a) :=
  (contDiff_band a).contMDiff

theorem mfderiv_band_injective {a : ℝ} (ha : 0 < a) (ha' : a < π / 2) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (band a) p) := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_band_injective ha ha' hp

/-! ### The circles and the stadium as knots -/

/-- The stadium as a knot in `ℝ³`. -/
def knot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => curve) (fun _ => contDiff_curve) (fun _ => periodic_curve)
    (fun _ => deriv_curve_ne_zero) (fun i j _ _ h => ⟨Subsingleton.elim i j, curve_injective h⟩)

theorem carrier_knot : knot.carrier = Set.range curve := by
  ext x
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, rfl⟩

/-- The first component of the standard trivial link with two components is the unit circle with
centre `(0, 0, 0)`. -/
theorem carrier_unlink_zero :
    ((Knot.unlink 2).component 0).carrier = Set.range (Knot.xyCircle 0) := by
  have e : ∀ t, (Knot.unlink 2) 0 t = Knot.xyCircle 0 t := fun t => by
    change Knot.xyCircle (3 * (((0 : Fin 2) : ℕ) : ℝ)) t = _
    norm_num
  ext x
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, (e t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, e t⟩

/-- The second component of the standard trivial link with two components is the unit circle with
centre `(3, 0, 0)`. -/
theorem carrier_unlink_one :
    ((Knot.unlink 2).component 1).carrier = Set.range (Knot.xyCircle 3) := by
  have e : ∀ t, (Knot.unlink 2) 1 t = Knot.xyCircle 3 t := fun t => by
    change Knot.xyCircle (3 * (((1 : Fin 2) : ℕ) : ℝ)) t = _
    norm_num
  ext x
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, (e t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, e t⟩

theorem disjoint_range_xyCircle :
    Disjoint (Set.range (Knot.xyCircle 0)) (Set.range (Knot.xyCircle 3)) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact xyCircle_zero_ne_xyCircle_three s t ht.symm

/-! ### The lifted stadium -/

/-- The stadium lifted off the plane over the band: the third coordinate is
`step (cos θ) (1 - step (cos θ))`, which vanishes exactly along the two circles. -/
def lift (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[curve θ 0, curve θ 1, step (Real.cos θ) * (1 - step (Real.cos θ))]

/-- The lifted stadium is in the plane `z = 0` only along the two circles. -/
theorem lift_apply_two_pos {θ : ℝ} (h1 : -3 / 5 < Real.cos θ) (h2 : Real.cos θ < 3 / 5) :
    0 < lift θ 2 :=
  mul_pos (step_pos h1) (sub_pos.2 (step_lt_one h2))

/-- The top of the lifted stadium is a point off the plane `z = 0`. -/
theorem lift_pi_div_two_apply_two_pos : 0 < lift (π / 2) 2 :=
  lift_apply_two_pos (by rw [Real.cos_pi_div_two]; norm_num) (by rw [Real.cos_pi_div_two]; norm_num)

theorem contDiff_lift : ContDiff ℝ ∞ lift := by
  have hs : ContDiff ℝ ∞ fun θ : ℝ => step (Real.cos θ) := contDiff_step.comp Real.contDiff_cos
  have hc := contDiff_euclidean.1 contDiff_curve
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact hs.mul (contDiff_const.sub hs)

theorem periodic_lift : Function.Periodic lift (2 * π) := by
  intro θ
  simp only [lift, periodic_curve θ, Real.cos_add_two_pi]

/-- The stadium is the lifted stadium with its third coordinate set to zero. -/
theorem curve_eq_of_lift_eq {θ θ' : ℝ} (h : lift θ = lift θ') : curve θ = curve θ' := by
  have h0 : lift θ 0 = lift θ' 0 := by rw [h]
  have h1 : lift θ 1 = lift θ' 1 := by rw [h]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · rfl

theorem lift_injective {θ θ' : ℝ} (h : lift θ = lift θ') : ∃ k : ℤ, θ - θ' = k * (2 * π) :=
  curve_injective (curve_eq_of_lift_eq h)

theorem deriv_lift_ne_zero (θ : ℝ) : deriv lift θ ≠ 0 := by
  intro h0
  apply deriv_curve_ne_zero θ
  have hd : DifferentiableAt ℝ lift θ := contDiff_lift.differentiable (by simp) θ
  have hd' : DifferentiableAt ℝ curve θ := contDiff_curve.differentiable (by simp) θ
  have e0 : deriv (fun θ => lift θ 0) θ = 0 := by
    rw [← deriv_euclidean_apply hd 0, h0]
    rfl
  have e1 : deriv (fun θ => lift θ 1) θ = 0 := by
    rw [← deriv_euclidean_apply hd 1, h0]
    rfl
  ext i
  rw [deriv_euclidean_apply hd' i]
  fin_cases i
  · exact e0
  · exact e1
  · exact deriv_const θ (0 : ℝ)

/-- The lifted stadium as a knot in `ℝ³`. -/
def liftKnot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => lift) (fun _ => contDiff_lift) (fun _ => periodic_lift)
    (fun _ => deriv_lift_ne_zero) (fun i j _ _ h => ⟨Subsingleton.elim i j, lift_injective h⟩)

/-! ### The circles, the strip and the stadium from their coordinates -/

section Coordinates

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A map of the plane given by the coordinates of the band of half-width `a` is that band. -/
theorem eq_band {a : ℝ} {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ s t, b (s, t) = !₂[Real.cos (a * (2 * t - 1)) +
      s * (3 - 2 * Real.cos (a * (2 * t - 1))), Real.sin (a * (2 * t - 1)), 0]) : b = band a :=
  funext fun p => (hb p.1 p.2).trans (band_eq a p).symm

/-- The image of a knot is the range of its parametrization. -/
theorem carrier_eq_range {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ∀ t, K 0 t = γ t) :
    K.carrier = Set.range γ := by
  ext x
  rw [Knot.Link.mem_carrier, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, by rw [Subsingleton.elim i 0, hK]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, hK t⟩

/-- A knot parametrized by `t ↦ (cos t, sin t, 0)` is the unit circle with centre `(0, 0, 0)`. -/
theorem carrier_eq_range_xyCircle_zero (hK : ∀ t, K 0 t = !₂[Real.cos t, Real.sin t, 0]) :
    K.carrier = Set.range (Knot.xyCircle 0) :=
  carrier_eq_range fun t => by rw [hK, Knot.xyCircle, zero_add]

/-- A knot parametrized by `t ↦ (3 + cos t, sin t, 0)` is the unit circle with centre
`(3, 0, 0)`. -/
theorem carrier_eq_range_xyCircle_three (hK : ∀ t, K 0 t = !₂[3 + Real.cos t, Real.sin t, 0]) :
    K.carrier = Set.range (Knot.xyCircle 3) :=
  carrier_eq_range fun t => by rw [hK, Knot.xyCircle]

/-- The first component of the standard trivial link with two components in coordinates. -/
theorem unlink_zero_apply (t : ℝ) :
    ((Knot.unlink 2).component 0) 0 t = !₂[Real.cos t, Real.sin t, 0] := by
  change Knot.xyCircle (3 * (((0 : Fin 2) : ℕ) : ℝ)) t = _
  rw [Knot.xyCircle]
  norm_num

/-- The second component of the standard trivial link with two components in coordinates. -/
theorem unlink_one_apply (t : ℝ) :
    ((Knot.unlink 2).component 1) 0 t = !₂[3 + Real.cos t, Real.sin t, 0] := by
  change Knot.xyCircle (3 * (((1 : Fin 2) : ℕ) : ℝ)) t = _
  rw [Knot.xyCircle]
  norm_num

end Coordinates

end CircleBand

end Kirby
