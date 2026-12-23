/-
A family of Möbius maps of three-space fixing the unit circle, and the matching
reparametrisations of the circle.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.StandardCap.Ambient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Möbius maps fixing the unit circle

For a real number `l` the map `Knot.SumUnique.push l` is the Möbius transformation of
three-space (with a point at infinity) that maps the unit sphere to itself, fixes the unit circle
of the plane `z = 0` as a set, preserves the plane `z = 0` and, for `0 < l < 1`, moves the points
of the circle away from `(1, 0, 0)` towards `(-1, 0, 0)`.  In the plane `z = 0`, read as the
complex line, it is `w ↦ (w - l) / (1 - l w)`.  Its only pole is the point `(1 / l, 0, 0)`, where
the denominator `Knot.SumUnique.den l` vanishes.

On the circle `push l` is undone by the reparametrisation `Knot.SumUnique.angle l`:
`push l (unknotCurve (angle l t)) = unknotCurve t`.

These maps are used to make all members of a family of knots contain the same right half of the
unit circle: as `l` tends to `1`, the map `push l` sends the complement of any ball around
`(1, 0, 0)` into the half-space `x < 0`.

## Main results

* `Knot.SumUnique.push_neg_push`: `push (-l)` is inverse to `push l`.
* `Knot.SumUnique.push_apply_zero_neg_of_far`: points far from `(1, 0, 0)` are sent into `x < 0`.
* `Knot.SumUnique.push_unknotCurve_angle`: the action on the unit circle.
* `Knot.SumUnique.hasDerivAt_angle`, `Knot.SumUnique.strictMono_angle`: the reparametrisation
  of the circle is a diffeomorphism.
-/

open scoped ContDiff

namespace Knot

namespace SumUnique

/-- The denominator of the Möbius map `push l` at the point `v`: the squared distance from `l • v`
to the point `(1, 0, 0)`.  It vanishes exactly at the pole `(1 / l, 0, 0)` of `push l`. -/
noncomputable def den (l : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - 2 * l * v 0 + l ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)

/-- The Möbius map of three-space that preserves the unit sphere, the plane `z = 0` and the unit
circle of that plane, and acts on this plane, read as the complex line, by
`w ↦ (w - l) / (1 - l w)`.  At its pole the formula returns the value of a division by zero. -/
noncomputable def push (l : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((1 + l ^ 2) * v 0 - l * (1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))) / den l v,
    (1 - l ^ 2) * v 1 / den l v, (1 - l ^ 2) * v 2 / den l v]

/-- The first coordinate of `push l v`. -/
theorem push_apply_zero (l : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    push l v 0 = ((1 + l ^ 2) * v 0 - l * (1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))) / den l v := rfl

/-- The second coordinate of `push l v`. -/
theorem push_apply_one (l : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    push l v 1 = (1 - l ^ 2) * v 1 / den l v := rfl

/-- The third coordinate of `push l v`. -/
theorem push_apply_two (l : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    push l v 2 = (1 - l ^ 2) * v 2 / den l v := rfl

/-- The denominator of `push l` at `v` is the squared distance from `l • v` to `(1, 0, 0)`. -/
theorem den_eq (l : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    den l v = (l * v 0 - 1) ^ 2 + l ^ 2 * (v 1 ^ 2 + v 2 ^ 2) := by
  unfold den; ring

/-- The map `push 0` is the identity. -/
theorem push_zero (v : EuclideanSpace ℝ (Fin 3)) : push 0 v = v := by
  ext i
  fin_cases i <;> simp [push, den]

/-- The denominator of `push (-l)` at the point `push l v`. -/
theorem den_neg_push {l : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : den l v ≠ 0) :
    den (-l) (push l v) = (1 - l ^ 2) ^ 2 / den l v := by
  have hD : den l v = 1 - 2 * l * v 0 + l ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := rfl
  rw [den, push_apply_zero, push_apply_one, push_apply_two]
  field_simp
  rw [hD]
  ring

/-- The map `push (-l)` undoes `push l`, away from the pole of `push l`. -/
theorem push_neg_push {l : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : den l v ≠ 0)
    (hl : l ^ 2 ≠ 1) : push (-l) (push l v) = v := by
  have hD : den l v = 1 - 2 * l * v 0 + l ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := rfl
  have h1 := den_neg_push h
  have hl' : (1 - l ^ 2) ≠ 0 := fun h0 => hl (by linarith)
  ext i
  fin_cases i
  · show push (-l) (push l v) 0 = v 0
    rw [push_apply_zero, h1, push_apply_zero, push_apply_one, push_apply_two]
    field_simp
    rw [hD]
    ring
  · show push (-l) (push l v) 1 = v 1
    rw [push_apply_one, h1, push_apply_one]
    field_simp
  · show push (-l) (push l v) 2 = v 2
    rw [push_apply_two, h1, push_apply_two]
    field_simp

/-- For `l ≥ 0` the pole of `push l` is not in the half-space `x < 0`. -/
theorem den_pos_of_apply_zero_neg {l : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hl : 0 ≤ l)
    (hv : v 0 < 0) : 0 < den l v := by
  unfold den
  have h1 : 0 ≤ l * -v 0 := mul_nonneg hl (by linarith)
  have h2 : 0 ≤ l ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by positivity
  nlinarith

/-- For `l ≥ 0` the map `push l` preserves the half-space `x < 0`. -/
theorem push_apply_zero_neg {l : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hl : 0 ≤ l) (hv : v 0 < 0) :
    push l v 0 < 0 := by
  have hD : 0 < den l v := den_pos_of_apply_zero_neg hl hv
  rw [push_apply_zero]
  apply div_neg_of_neg_of_pos _ hD
  have h1 : 0 ≤ l * (1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := mul_nonneg hl (by positivity)
  have h2 : (1 + l ^ 2) * v 0 < 0 := mul_neg_of_pos_of_neg (by positivity) hv
  linarith

/-- The first coordinate of `push l v` is negative as soon as `v` is at distance at least `r`
from `(1, 0, 0)` and `l` is close enough to `1`. -/
theorem push_apply_zero_neg_of_far {l r : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hl0 : 0 < l)
    (hr : 0 < r) (h1 : (1 - l) ^ 2 * (1 + r) < l * r ^ 2) (h2 : 1 - l < l * r)
    (hv : r ^ 2 ≤ (v 0 - 1) ^ 2 + v 1 ^ 2 + v 2 ^ 2) : 0 < den l v ∧ push l v 0 < 0 := by
  set q : ℝ := (v 0 - 1) ^ 2 + v 1 ^ 2 + v 2 ^ 2 with hq
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hv
  -- the denominator is the squared distance from `l • v` to `(1, 0, 0)`
  have hD : 0 < den l v := by
    rw [den_eq]
    by_contra hcon
    have h0 : (l * v 0 - 1) ^ 2 + l ^ 2 * (v 1 ^ 2 + v 2 ^ 2) = 0 :=
      le_antisymm (not_lt.1 hcon) (by positivity)
    have hc : 0 ≤ l ^ 2 * (v 1 ^ 2 + v 2 ^ 2) := by positivity
    have ha : (l * v 0 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (l * v 0 - 1)]
    have hb : l ^ 2 * (v 1 ^ 2 + v 2 ^ 2) = 0 := by linarith
    have ha' : l * v 0 = 1 := by
      have := (pow_eq_zero_iff (two_ne_zero)).1 ha
      linarith
    have hb' : v 1 ^ 2 + v 2 ^ 2 = 0 := by
      rcases mul_eq_zero.1 hb with h | h
      · exact absurd ((pow_eq_zero_iff (two_ne_zero)).1 h) hl0.ne'
      · exact h
    -- then `l² q = (1 - l)²`, against `h2`
    have hlq : l ^ 2 * q = (1 - l) ^ 2 := by
      rw [hq]
      have : l ^ 2 * ((v 0 - 1) ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
          (l * v 0 - l) ^ 2 + l ^ 2 * (v 1 ^ 2 + v 2 ^ 2) := by ring
      rw [this, hb', ha']
      ring
    have h3 : (1 - l) ^ 2 < (l * r) ^ 2 := by
      by_cases h1l : 0 ≤ 1 - l
      · exact pow_lt_pow_left₀ h2 h1l (by norm_num)
      · nlinarith [mul_pos hl0 hr]
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg l)]
  refine ⟨hD, ?_⟩
  rw [push_apply_zero]
  apply div_neg_of_neg_of_pos _ hD
  -- numerator `= -l q + (1 - l)² x`
  have hnum : (1 + l ^ 2) * v 0 - l * (1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) =
      -(l * q) + (1 - l) ^ 2 * v 0 := by rw [hq]; ring
  rw [hnum]
  -- `x ≤ 1 + √q`; use `s = √q ≥ r`
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = q := ⟨Real.sqrt q, Real.sqrt_nonneg q,
    Real.sq_sqrt hq0.le⟩
  have hrs : r ≤ s := by nlinarith
  have hx : v 0 ≤ 1 + s := by
    have : (v 0 - 1) ^ 2 ≤ s ^ 2 := by rw [hs, hq]; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    nlinarith [abs_le_of_sq_le_sq' this hs0]
  have key : (1 - l) ^ 2 * (1 + s) < l * s ^ 2 := by
    have e : l * s ^ 2 * (1 + r) - l * r ^ 2 * (1 + s) = l * (s - r) * (s + r + s * r) := by ring
    have h5 : 0 ≤ l * (s - r) * (s + r + s * r) :=
      mul_nonneg (mul_nonneg hl0.le (by linarith)) (by positivity)
    have h6 : (1 - l) ^ 2 * (1 + r) * (1 + s) < l * s ^ 2 * (1 + r) := by
      have := mul_lt_mul_of_pos_right h1 (by linarith : (0 : ℝ) < 1 + s)
      linarith
    have h7 : 0 < 1 + r := by linarith
    nlinarith
  have h8 : (1 - l) ^ 2 * v 0 ≤ (1 - l) ^ 2 * (1 + s) :=
    mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  rw [← hs]
  linarith

/-- The denominator of `push l` on the unit circle. -/
theorem den_unknotCurve (l s : ℝ) : den l (unknotCurve s) = 1 - 2 * l * Real.cos s + l ^ 2 := by
  have h := Real.sin_sq_add_cos_sq s
  show 1 - 2 * l * Real.cos s + l ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2 + (0 : ℝ) ^ 2) = _
  nlinarith [h]

/-- For `|l| < 1` the pole of `push l` is not on the unit circle. -/
theorem den_unknotCurve_pos {l : ℝ} (hl : |l| < 1) (s : ℝ) : 0 < den l (unknotCurve s) := by
  rw [den_unknotCurve]
  have h1 := abs_lt.1 hl
  have h2 := Real.neg_one_le_cos s
  have h3 := Real.cos_le_one s
  rcases le_total 0 l with h0 | h0
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h3), mul_pos (sub_pos.2 h1.2) (sub_pos.2 h1.2)]
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) (by linarith : (0 : ℝ) ≤ Real.cos s + 1),
      mul_pos (by linarith : (0 : ℝ) < 1 + l) (by linarith : (0 : ℝ) < 1 + l)]

/-- The image of a point of the unit circle under `push l`. -/
theorem push_unknotCurve (l s : ℝ) : push l (unknotCurve s) =
    !₂[((1 + l ^ 2) * Real.cos s - 2 * l) / (1 - 2 * l * Real.cos s + l ^ 2),
      (1 - l ^ 2) * Real.sin s / (1 - 2 * l * Real.cos s + l ^ 2), 0] := by
  have h := Real.sin_sq_add_cos_sq s
  have hn : Real.cos s ^ 2 + Real.sin s ^ 2 + (0 : ℝ) ^ 2 = 1 := by nlinarith [h]
  unfold push
  rw [den_unknotCurve]
  show !₂[((1 + l ^ 2) * Real.cos s - l * (1 + (Real.cos s ^ 2 + Real.sin s ^ 2 + (0 : ℝ) ^ 2))) /
      (1 - 2 * l * Real.cos s + l ^ 2), (1 - l ^ 2) * Real.sin s / (1 - 2 * l * Real.cos s + l ^ 2),
      (1 - l ^ 2) * (0 : ℝ) / (1 - 2 * l * Real.cos s + l ^ 2)] = _
  rw [hn]
  congr 2
  · ring
  · simp

/-- The map `(l, v) ↦ push l v` is smooth along smooth data that avoid the poles. -/
theorem contDiff_push_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {l : G → ℝ}
    {γ : G → EuclideanSpace ℝ (Fin 3)} (hl : ContDiff ℝ ∞ l) (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ p, den (l p) (γ p) ≠ 0) : ContDiff ℝ ∞ fun p => push (l p) (γ p) := by
  have h0 : ContDiff ℝ ∞ fun p => γ p 0 := (contDiff_euclidean.1 hγ) 0
  have h1 : ContDiff ℝ ∞ fun p => γ p 1 := (contDiff_euclidean.1 hγ) 1
  have h2 : ContDiff ℝ ∞ fun p => γ p 2 := (contDiff_euclidean.1 hγ) 2
  have hN : ContDiff ℝ ∞ fun p => γ p 0 ^ 2 + γ p 1 ^ 2 + γ p 2 ^ 2 :=
    ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)
  have hD : ContDiff ℝ ∞ fun p => den (l p) (γ p) :=
    ((contDiff_const.sub ((contDiff_const.mul hl).mul h0)).add ((hl.pow 2).mul hN))
  unfold push
  exact Link.contDiff_vec3
    (((((contDiff_const.add (hl.pow 2)).mul h0).sub (hl.mul (contDiff_const.add hN))).div hD h))
    ((((contDiff_const.sub (hl.pow 2)).mul h1).div hD h))
    ((((contDiff_const.sub (hl.pow 2)).mul h2).div hD h))

/-- The complement of the pole of `push l` is open. -/
theorem isOpen_den_ne_zero (l : ℝ) : IsOpen {v : EuclideanSpace ℝ (Fin 3) | den l v ≠ 0} := by
  have hc : Continuous (den l) := by
    unfold den
    have c0 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    have c1 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 1 :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    have c2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    fun_prop
  exact isOpen_ne_fun hc continuous_const

/-- The map `push l` is differentiable away from its pole. -/
theorem differentiableAt_push {l : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : den l v ≠ 0) :
    DifferentiableAt ℝ (push l) v := by
  have h0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => w 0) v :=
    differentiableAt_euclidean.1 differentiableAt_id 0
  have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => w 1) v :=
    differentiableAt_euclidean.1 differentiableAt_id 1
  have h2 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => w 2) v :=
    differentiableAt_euclidean.1 differentiableAt_id 2
  have hN : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 3) => w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) v :=
    ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)
  have hD : DifferentiableAt ℝ (den l) v :=
    (((differentiableAt_const _).sub ((differentiableAt_const _).mul h0)).add
      ((differentiableAt_const _).mul hN))
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · show DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) =>
      ((1 + l ^ 2) * w 0 - l * (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))) / den l w) v
    simp only [div_eq_mul_inv]
    exact (((differentiableAt_const _).mul h0).sub
      ((differentiableAt_const _).mul ((differentiableAt_const _).add hN))).mul (hD.inv h)
  · show DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => (1 - l ^ 2) * w 1 / den l w) v
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const _).mul h1).mul (hD.inv h)
  · show DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => (1 - l ^ 2) * w 2 / den l w) v
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const _).mul h2).mul (hD.inv h)

/-- The image under `push l` of a curve with nonzero velocity has nonzero velocity. -/
theorem deriv_push_comp_ne_zero {l : ℝ} (hl : l ^ 2 ≠ 1) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (hd : deriv γ t ≠ 0) (h : den l (γ t) ≠ 0) :
    deriv (fun s => push l (γ s)) t ≠ 0 := by
  intro h0
  apply hd
  have hl' : (1 - l ^ 2) ≠ 0 := fun h0 => hl (by linarith)
  have h1 : DifferentiableAt ℝ (push l) (γ t) := differentiableAt_push h
  have h2 : den (-l) (push l (γ t)) ≠ 0 := by
    rw [den_neg_push h]
    exact div_ne_zero (pow_ne_zero 2 hl') h
  have h3 : DifferentiableAt ℝ (push (-l)) (push l (γ t)) := differentiableAt_push h2
  have h4 : HasDerivAt (fun s => push l (γ s)) 0 t := by
    have := (h1.comp t hγ).hasDerivAt
    rw [show deriv (push l ∘ γ) t = 0 from h0] at this
    exact this
  have h5 : HasDerivAt (fun s => push (-l) (push l (γ s))) 0 t := by
    have := h3.hasFDerivAt.comp_hasDerivAt t h4
    rw [map_zero] at this
    exact this
  have h6 : (fun s => push (-l) (push l (γ s))) =ᶠ[nhds t] γ := by
    have : ∀ᶠ s in nhds t, den l (γ s) ≠ 0 :=
      hγ.continuousAt.eventually ((isOpen_den_ne_zero l).mem_nhds h)
    filter_upwards [this] with s hs
    exact push_neg_push hs hl
  exact (h5.congr_of_eventuallyEq h6.symm).deriv

/-- The reparametrisation of the circle that matches `push`: the point of the unit circle with
parameter `angle l t` is the image under `push (-l)` of the point with parameter `t`. -/
noncomputable def angle (l t : ℝ) : ℝ :=
  t - 2 * Real.arctan (l * Real.sin t / (1 + l * Real.cos t))

/-- For `|l| < 1` the denominator in the definition of `angle l` is positive. -/
theorem one_add_mul_cos_pos {l : ℝ} (hl : |l| < 1) (t : ℝ) : 0 < 1 + l * Real.cos t := by
  have h1 := abs_lt.1 hl
  have h2 := Real.neg_one_le_cos t
  have h3 := Real.cos_le_one t
  rcases le_total 0 l with h0 | h0
  · nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ Real.cos t + 1)]
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 h3)]

/-- The reparametrisation `angle 0` is the identity. -/
theorem angle_zero_left (t : ℝ) : angle 0 t = t := by
  simp [angle]

/-- The reparametrisation `angle l` commutes with the shifts by multiples of `2π`. -/
theorem angle_add_int_mul_two_pi (l t : ℝ) (n : ℤ) :
    angle l (t + n * (2 * Real.pi)) = angle l t + n * (2 * Real.pi) := by
  unfold angle
  rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  ring

/-- The reparametrisation `angle l` commutes with the shift by `2π`. -/
theorem angle_add_two_pi (l t : ℝ) : angle l (t + 2 * Real.pi) = angle l t + 2 * Real.pi := by
  have := angle_add_int_mul_two_pi l t 1
  simpa using this

/-- The cosine of twice the arctangent of a quotient. -/
theorem cos_two_mul_arctan_div {a b : ℝ} (ha : a ≠ 0) :
    Real.cos (2 * Real.arctan (b / a)) = (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) := by
  have h : (0 : ℝ) < 1 + (b / a) ^ 2 := by positivity
  have h' : (0 : ℝ) < a ^ 2 + b ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

/-- The sine of twice the arctangent of a quotient. -/
theorem sin_two_mul_arctan_div {a b : ℝ} (ha : a ≠ 0) :
    Real.sin (2 * Real.arctan (b / a)) = 2 * a * b / (a ^ 2 + b ^ 2) := by
  have h : (0 : ℝ) < 1 + (b / a) ^ 2 := by positivity
  have h' : (0 : ℝ) < a ^ 2 + b ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hs0 : Real.sqrt (1 + (b / a) ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have e : 2 * (b / a / Real.sqrt (1 + (b / a) ^ 2)) * (1 / Real.sqrt (1 + (b / a) ^ 2)) =
      2 * (b / a) / (Real.sqrt (1 + (b / a) ^ 2)) ^ 2 := by
    field_simp
  rw [e, Real.sq_sqrt h.le]
  field_simp

/-- The cosine of `angle l t`. -/
theorem cos_angle {l : ℝ} (hl : |l| < 1) (t : ℝ) : Real.cos (angle l t) =
    ((1 + l ^ 2) * Real.cos t + 2 * l) / (1 + 2 * l * Real.cos t + l ^ 2) := by
  have h1 : 0 < 1 + l * Real.cos t := one_add_mul_cos_pos hl t
  have hsc := Real.sin_sq_add_cos_sq t
  have e : (1 + l * Real.cos t) ^ 2 + (l * Real.sin t) ^ 2 = 1 + 2 * l * Real.cos t + l ^ 2 := by
    linear_combination l ^ 2 * hsc
  have h2 : 0 < 1 + 2 * l * Real.cos t + l ^ 2 := by
    rw [← e]; positivity
  unfold angle
  rw [Real.cos_sub, cos_two_mul_arctan_div h1.ne', sin_two_mul_arctan_div h1.ne', e,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_left_inj' h2.ne']
  linear_combination (2 * l + l ^ 2 * Real.cos t) * hsc

/-- The sine of `angle l t`. -/
theorem sin_angle {l : ℝ} (hl : |l| < 1) (t : ℝ) : Real.sin (angle l t) =
    (1 - l ^ 2) * Real.sin t / (1 + 2 * l * Real.cos t + l ^ 2) := by
  have h1 : 0 < 1 + l * Real.cos t := one_add_mul_cos_pos hl t
  have hsc := Real.sin_sq_add_cos_sq t
  have e : (1 + l * Real.cos t) ^ 2 + (l * Real.sin t) ^ 2 = 1 + 2 * l * Real.cos t + l ^ 2 := by
    linear_combination l ^ 2 * hsc
  have h2 : 0 < 1 + 2 * l * Real.cos t + l ^ 2 := by
    rw [← e]; positivity
  unfold angle
  rw [Real.sin_sub, cos_two_mul_arctan_div h1.ne', sin_two_mul_arctan_div h1.ne', e,
    ← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_left_inj' h2.ne']
  linear_combination (- l ^ 2 * Real.sin t) * hsc

/-- For `|l| < 1` the denominator of the cosine and the sine of `angle l t` is positive. -/
theorem one_add_two_mul_cos_add_sq_pos {l : ℝ} (hl : |l| < 1) (t : ℝ) :
    0 < 1 + 2 * l * Real.cos t + l ^ 2 := by
  have h := den_unknotCurve_pos (l := -l) (by rwa [abs_neg]) t
  rw [den_unknotCurve] at h
  have e : 1 - 2 * -l * Real.cos t + (-l) ^ 2 = 1 + 2 * l * Real.cos t + l ^ 2 := by ring
  rwa [e] at h

/-- The circle reparametrised by `angle l` is the image of the circle under `push (-l)`. -/
theorem unknotCurve_angle {l : ℝ} (hl : |l| < 1) (t : ℝ) :
    unknotCurve (angle l t) = push (-l) (unknotCurve t) := by
  rw [push_unknotCurve]
  show !₂[Real.cos (angle l t), Real.sin (angle l t), 0] = _
  rw [cos_angle hl, sin_angle hl]
  have e : 1 - 2 * -l * Real.cos t + (-l) ^ 2 = 1 + 2 * l * Real.cos t + l ^ 2 := by ring
  have e1 : (1 + (-l) ^ 2) * Real.cos t - 2 * -l = (1 + l ^ 2) * Real.cos t + 2 * l := by ring
  have e2 : (1 - (-l) ^ 2) = 1 - l ^ 2 := by ring
  rw [e, e1, e2]

/-- `push l` undoes the reparametrisation of the circle by `angle l`. -/
theorem push_unknotCurve_angle {l : ℝ} (hl : |l| < 1) (t : ℝ) :
    push l (unknotCurve (angle l t)) = unknotCurve t := by
  rw [unknotCurve_angle hl]
  have h1 : den (-l) (unknotCurve t) ≠ 0 := (den_unknotCurve_pos (by rwa [abs_neg]) t).ne'
  have h2 : (-l) ^ 2 ≠ 1 := by
    have := abs_lt.1 hl
    intro h
    nlinarith
  have := push_neg_push h1 h2
  rwa [neg_neg] at this

/-- For `0 ≤ l < 1` the reparametrisation `angle l` moves every point of the circle towards the
point with parameter `0`. -/
theorem cos_le_cos_angle {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (t : ℝ) :
    Real.cos t ≤ Real.cos (angle l t) := by
  have hl : |l| < 1 := abs_lt.2 ⟨by linarith, hl1⟩
  rw [cos_angle hl, le_div_iff₀ (one_add_two_mul_cos_add_sq_pos hl t)]
  have hsc := Real.sin_sq_add_cos_sq t
  nlinarith [mul_nonneg hl0 (sq_nonneg (Real.sin t))]

/-- The map `(l, t) ↦ angle l t` is smooth along smooth data with `|l| < 1`. -/
theorem contDiff_angle_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {l τ : G → ℝ}
    (hl : ContDiff ℝ ∞ l) (hτ : ContDiff ℝ ∞ τ) (h : ∀ p, |l p| < 1) :
    ContDiff ℝ ∞ fun p => angle (l p) (τ p) := by
  unfold angle
  exact hτ.sub (contDiff_const.mul (Real.contDiff_arctan.comp
    ((hl.mul (Real.contDiff_sin.comp hτ)).div
      (contDiff_const.add (hl.mul (Real.contDiff_cos.comp hτ)))
      (fun p => (one_add_mul_cos_pos (h p) _).ne'))))

/-- The derivative of the reparametrisation `angle l`. -/
theorem hasDerivAt_angle {l : ℝ} (hl : |l| < 1) (t : ℝ) :
    HasDerivAt (angle l) ((1 - l ^ 2) / (1 + 2 * l * Real.cos t + l ^ 2)) t := by
  have h1 : 0 < 1 + l * Real.cos t := one_add_mul_cos_pos hl t
  have h2 : 0 < 1 + 2 * l * Real.cos t + l ^ 2 := one_add_two_mul_cos_add_sq_pos hl t
  have hsc := Real.sin_sq_add_cos_sq t
  have hq : HasDerivAt (fun s => l * Real.sin s / (1 + l * Real.cos s))
      ((l * Real.cos t * (1 + l * Real.cos t) - l * Real.sin t * (l * -Real.sin t)) /
        (1 + l * Real.cos t) ^ 2) t :=
    ((Real.hasDerivAt_sin t).const_mul l).div
      (((Real.hasDerivAt_cos t).const_mul l).const_add 1) h1.ne'
  have h3 := ((hasDerivAt_id t).sub ((hq.arctan).const_mul 2))
  have e : (1 : ℝ) - 2 * (1 / (1 + (l * Real.sin t / (1 + l * Real.cos t)) ^ 2) *
      ((l * Real.cos t * (1 + l * Real.cos t) - l * Real.sin t * (l * -Real.sin t)) /
        (1 + l * Real.cos t) ^ 2)) = (1 - l ^ 2) / (1 + 2 * l * Real.cos t + l ^ 2) := by
    have e0 : (1 + l * Real.cos t) ^ 2 + (l * Real.sin t) ^ 2 =
        1 + 2 * l * Real.cos t + l ^ 2 := by
      linear_combination l ^ 2 * hsc
    have e1 : 1 + (l * Real.sin t / (1 + l * Real.cos t)) ^ 2 =
        (1 + 2 * l * Real.cos t + l ^ 2) / (1 + l * Real.cos t) ^ 2 := by
      rw [← e0]
      field_simp
    have e2 : l * Real.cos t * (1 + l * Real.cos t) - l * Real.sin t * (l * -Real.sin t) =
        l * Real.cos t + l ^ 2 := by
      linear_combination l ^ 2 * hsc
    rw [e1, e2]
    field_simp
    ring
  rw [e] at h3
  exact h3

/-- For `|l| < 1` the derivative of `angle l` is positive. -/
theorem deriv_angle_pos {l : ℝ} (hl : |l| < 1) (t : ℝ) : 0 < deriv (angle l) t := by
  rw [(hasDerivAt_angle hl t).deriv]
  have := abs_lt.1 hl
  exact div_pos (by nlinarith) (one_add_two_mul_cos_add_sq_pos hl t)

/-- For `|l| < 1` the reparametrisation `angle l` is strictly increasing. -/
theorem strictMono_angle {l : ℝ} (hl : |l| < 1) : StrictMono (angle l) :=
  strictMono_of_deriv_pos (deriv_angle_pos hl)

/-- Two parameters whose images under `angle l` differ by a multiple of the period differ by the
same multiple. -/
theorem sub_eq_of_angle_sub_eq {l : ℝ} (hl : |l| < 1) {s t : ℝ} {n : ℤ}
    (h : angle l s - angle l t = n * (2 * Real.pi)) : s - t = n * (2 * Real.pi) := by
  have h1 : angle l s = angle l (t + n * (2 * Real.pi)) := by
    rw [angle_add_int_mul_two_pi]
    linarith
  have := (strictMono_angle hl).injective h1
  linarith

end SumUnique

end Knot
