/-
Local geodesics and curves of directions at the origin.
-/
import Canon.Lemmas.Geometry.CATZero.RadialScaling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Curves of directions

In a space with a radial structure a local geodesic between unit points that subtends the angle
`θ < π` projects to a curve of unit points parametrised by the angle, and such a curve spans a
local geodesic. Angles at the origin satisfy the triangle inequality.

## Main results

* `Metric.RadialStructure.cos_add_le_inner`: the triangle inequality for angles.
* `Metric.RadialStructure.inner_direction`: the directions of a local geodesic.
* `Metric.RadialStructure.isLocalGeodesicOn_chord`: a curve of directions spans a local geodesic.
-/

open Set Filter Topology

namespace Metric

namespace RadialStructure

variable {X : Type*} [PseudoMetricSpace X] (R : RadialStructure X) {θ : ℝ}

/-- The height along the segment from the first unit vector to the one at angle `θ`. -/
noncomputable def chordNorm (θ t : ℝ) : ℝ :=
  √((1 - t + t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2)

/-- The angle along the segment from the first unit vector to the one at angle `θ`. -/
noncomputable def chordAngle (θ t : ℝ) : ℝ :=
  Real.arccos ((1 - t + t * Real.cos θ) / chordNorm θ t)

/-- The time at which the segment passes the angle `φ`. -/
noncomputable def angleTime (θ φ : ℝ) : ℝ :=
  Real.sin φ / (Real.sin φ + Real.sin (θ - φ))

/-- The factor from the segment to the unit circle at the angle `φ`. -/
noncomputable def angleFactor (θ φ : ℝ) : ℝ :=
  (Real.sin φ + Real.sin (θ - φ)) / Real.sin θ

/-- The direction of the curve `γ` at the angle `φ`. -/
noncomputable def direction (γ : ℝ → X) (θ φ : ℝ) : X :=
  R.scale (angleFactor θ φ) (γ (angleTime θ φ))

/-- The curve spanned by the directions `ζ`. -/
noncomputable def chord (ζ : ℝ → X) (θ t : ℝ) : X :=
  R.scale (chordNorm θ t) (ζ (chordAngle θ t))

/-- The segment keeps away from the centre. -/
theorem chordNorm_pos (hθ : 0 < θ) (hθ' : θ < Real.pi) (t : ℝ) : 0 < chordNorm θ t := by
  refine Real.sqrt_pos.2 ?_
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (pow_two_pos_of_ne_zero (mul_ne_zero ht (Real.sin_pos_of_pos_of_lt_pi hθ hθ').ne'))

/-- The components of the segment in polar coordinates. -/
theorem chord_polar (hθ : 0 < θ) (hθ' : θ < Real.pi) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chordNorm θ t * Real.cos (chordAngle θ t) = 1 - t + t * Real.cos θ ∧
      chordNorm θ t * Real.sin (chordAngle θ t) = t * Real.sin θ := by
  have hn := chordNorm_pos hθ hθ' t
  have hs : 0 ≤ t * Real.sin θ := mul_nonneg ht.1 (Real.sin_pos_of_pos_of_lt_pi hθ hθ').le
  have hsq : chordNorm θ t ^ 2 = (1 - t + t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hle : |1 - t + t * Real.cos θ| ≤ chordNorm θ t :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h₁ := (abs_le.1 hle).1
  have h₂ := (abs_le.1 hle).2
  constructor
  · rw [chordAngle, Real.cos_arccos ((le_div_iff₀ hn).2 (by linarith))
      ((div_le_one hn).2 h₂), mul_div_cancel₀ _ hn.ne']
  · rw [chordAngle, Real.sin_arccos, ← Real.sqrt_sq hn.le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hn.le, div_pow, mul_one_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hn.ne'),
      show chordNorm θ t ^ 2 - (1 - t + t * Real.cos θ) ^ 2 = (t * Real.sin θ) ^ 2 by linarith,
      Real.sqrt_sq hs]

/-- The point at the angle `A` of the plane segment over the angle `A + B`. -/
theorem exists_collinear {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hAB : A + B < Real.pi) :
    ∃ l₁ l₂ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧
      (1 + (Real.sin (A + B) / (Real.sin A + Real.sin B)) ^ 2 -
          2 * (Real.sin (A + B) / (Real.sin A + Real.sin B)) * Real.cos A = l₁ ^ 2 ∧
        (Real.sin (A + B) / (Real.sin A + Real.sin B)) ^ 2 + 1 -
          2 * (Real.sin (A + B) / (Real.sin A + Real.sin B)) * Real.cos B = l₂ ^ 2 ∧
        (l₁ + l₂) ^ 2 = 2 - 2 * Real.cos (A + B)) := by
  have sA := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have sB := Real.sin_nonneg_of_nonneg_of_le_pi hB (by linarith)
  set S := Real.sin A + Real.sin B
  have hS : 0 < S := add_pos_of_pos_of_nonneg sA sB
  have hE : 0 ≤ 2 - 2 * Real.cos (A + B) := by linarith [Real.cos_le_one (A + B)]
  refine ⟨Real.sin A * √(2 - 2 * Real.cos (A + B)) / S,
    Real.sin B * √(2 - 2 * Real.cos (A + B)) / S, by positivity, by positivity, ?_⟩
  have pA := Real.sin_sq_add_cos_sq A
  have pB := Real.sin_sq_add_cos_sq B
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hE, Real.sin_add, Real.cos_add]
    field_simp
    simp only [S]
    linear_combination (-(Real.sin B) ^ 2 - 2 * Real.sin A * Real.sin B) * pA +
      Real.sin A ^ 2 * pB
  · rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hE, Real.sin_add, Real.cos_add]
    field_simp
    simp only [S]
    linear_combination (Real.sin B) ^ 2 * pA +
      (-Real.sin A ^ 2 - 2 * Real.sin A * Real.sin B) * pB
  · rw [← add_div, ← add_mul, div_pow, mul_pow, Real.sq_sqrt hE, mul_div_assoc]
    field_simp
    simp only [S]
    ring

/-- Angles at the origin satisfy the triangle inequality. -/
theorem cos_add_le_inner (hG : HasGeodesics X) {x p z : X} (hx : dist R.origin x = 1)
    (hp : dist R.origin p = 1) (hz : dist R.origin z = 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A + B < Real.pi) (h₁ : Real.cos A ≤ R.inner x p) (h₂ : Real.cos B ≤ R.inner p z) :
    Real.cos (A + B) ≤ R.inner x z := by
  -- the point of the ray at `p` on the segment from `x` to the point at angle `A + B`
  obtain ⟨c, hc, l₁, l₂, hl₁, hl₂, hsum⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∃ l₁ l₂ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧
      (1 + c ^ 2 - 2 * c * Real.cos A = l₁ ^ 2 ∧ c ^ 2 + 1 - 2 * c * Real.cos B = l₂ ^ 2 ∧
        (l₁ + l₂) ^ 2 = 2 - 2 * Real.cos (A + B)) := by
    rcases hA.eq_or_lt with rfl | hA'
    · refine ⟨1, zero_le_one, 0, √(2 - 2 * Real.cos B), le_rfl, Real.sqrt_nonneg _, ?_⟩
      have h := Real.sq_sqrt (by linarith [Real.cos_le_one B] : 0 ≤ 2 - 2 * Real.cos B)
      rw [Real.cos_zero, zero_add, zero_add, h]
      constructor <;> [skip; constructor] <;> ring
    refine ⟨Real.sin (A + B) / (Real.sin A + Real.sin B), div_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hAB.le) (add_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hA (by linarith))
        (Real.sin_nonneg_of_nonneg_of_le_pi hB (by linarith))), exists_collinear hA' hB hAB⟩
  obtain ⟨e₁, e₂, e₃⟩ := hsum
  have d₁ := R.sq_dist_scale hG zero_le_one hc x p
  have d₂ := R.sq_dist_scale hG hc zero_le_one p z
  rw [R.scale_one, hx, hp] at d₁
  rw [R.scale_one, hp, hz] at d₂
  have t₁ : dist x (R.scale c p) ≤ l₁ := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hl₁ two_ne_zero).1 ?_
    rw [d₁, ← e₁]
    nlinarith
  have t₂ : dist (R.scale c p) z ≤ l₂ := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hl₂ two_ne_zero).1 ?_
    rw [d₂, ← e₂]
    nlinarith
  have t := pow_le_pow_left₀ dist_nonneg ((dist_triangle x _ z).trans (add_le_add t₁ t₂)) 2
  rw [R.sq_dist_eq, hx, hz, e₃] at t
  linarith

/-- A curve of directions spans a local geodesic between its ends. -/
theorem isLocalGeodesicOn_chord (hG : HasGeodesics X) {ζ : ℝ → X} (hθ : 0 < θ) (hθ' : θ < Real.pi)
    (hnorm : ∀ φ, dist R.origin (ζ φ) = 1)
    (hζ : ∀ φ, ∃ δ > 0, ∀ u ∈ ball φ δ, ∀ w ∈ ball φ δ, R.inner (ζ u) (ζ w) = Real.cos (u - w)) :
    IsLocalGeodesicOn (R.chord ζ θ) √(2 - 2 * Real.cos θ) (Icc 0 1) := by
  intro t ht
  obtain ⟨δ, hδ, hloc⟩ := hζ (chordAngle θ t)
  have hn := chordNorm_pos hθ hθ'
  have hc : Continuous (chordAngle θ) := by
    unfold chordAngle
    refine Real.continuous_arccos.comp (Continuous.div (by fun_prop) ?_ fun s => (hn s).ne')
    unfold chordNorm
    fun_prop
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := t)) δ hδ
  refine ⟨η, hη, fun u hu w hw => ?_⟩
  have hi := hloc _ (hη' (mem_ball.1 hu.2)) _ (hη' (mem_ball.1 hw.2))
  have hd := R.sq_dist_scale hG (hn u).le (hn w).le (ζ (chordAngle θ u)) (ζ (chordAngle θ w))
  rw [hnorm, hnorm, hi, Real.cos_sub] at hd
  obtain ⟨cu, su⟩ := chord_polar hθ hθ' hu.1
  obtain ⟨cw, sw⟩ := chord_polar hθ hθ' hw.1
  have e : dist (R.chord ζ θ u) (R.chord ζ θ w) ^ 2 =
      (√(2 - 2 * Real.cos θ) * |u - w|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [Real.cos_le_one θ]), sq_abs]
    unfold chord
    rw [hd]
    have nu : chordNorm θ u ^ 2 = (1 - u + u * Real.cos θ) ^ 2 + (u * Real.sin θ) ^ 2 := by
      rw [← cu, ← su]
      linear_combination (-(chordNorm θ u) ^ 2) *
        Real.sin_sq_add_cos_sq (chordAngle θ u)
    have nw : chordNorm θ w ^ 2 = (1 - w + w * Real.cos θ) ^ 2 + (w * Real.sin θ) ^ 2 := by
      rw [← cw, ← sw]
      linear_combination (-(chordNorm θ w) ^ 2) *
        Real.sin_sq_add_cos_sq (chordAngle θ w)
    linear_combination nu + nw - 2 * (chordNorm θ w * Real.cos (chordAngle θ w)) * cu -
      2 * (1 - u + u * Real.cos θ) * cw - 2 * (chordNorm θ w * Real.sin (chordAngle θ w)) * su -
      2 * (u * Real.sin θ) * sw + (u - w) ^ 2 * Real.sin_sq_add_cos_sq θ
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).1 e

/-- The time of an angle and its factor, combined. -/
theorem angleFactor_mul_angleTime {φ : ℝ} (hφ : φ ∈ Icc 0 θ) (hθ : 0 < θ) (hθ' : θ < Real.pi) :
    0 < angleFactor θ φ ∧ angleTime θ φ ∈ Icc (0 : ℝ) 1 ∧
      angleFactor θ φ * angleTime θ φ = Real.sin φ / Real.sin θ ∧
        angleFactor θ φ * (1 - angleTime θ φ) = Real.sin (θ - φ) / Real.sin θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have h₁ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans hθ'.le)
  have h₂ := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hφ.2) (by linarith [hφ.1])
  have hpos : 0 < Real.sin φ + Real.sin (θ - φ) := by
    rcases hφ.1.eq_or_lt with rfl | h
    · simpa using hs
    · exact add_pos_of_pos_of_nonneg (Real.sin_pos_of_pos_of_lt_pi h (by linarith [hφ.2])) h₂
  refine ⟨div_pos hpos hs, ⟨div_nonneg h₁ hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_, ?_⟩
  · rw [angleFactor, angleTime]
    field_simp
  · rw [angleFactor, angleTime]
    field_simp
    ring

/-- **The directions along a local geodesic between unit points.** -/
theorem inner_direction (hG : HasGeodesics X) {γ : ℝ → X} (hθ : 0 < θ) (hθ' : θ < Real.pi)
    (hγ : IsLocalGeodesicOn γ √(2 - 2 * Real.cos θ) (Icc 0 1))
    (h0 : dist R.origin (γ 0) = 1) (h1 : dist R.origin (γ 1) = 1) :
    (∀ φ ∈ Icc 0 θ, dist R.origin (R.direction γ θ φ) = 1) ∧
      ∀ φ ∈ Icc 0 θ, ∃ δ > 0, ∀ u ∈ Icc 0 θ ∩ ball φ δ, ∀ w ∈ Icc 0 θ ∩ ball φ δ,
        R.inner (R.direction γ θ u) (R.direction γ θ w) = Real.cos (u - w) := by
  have hL : √(2 - 2 * Real.cos θ) ^ 2 = 2 - 2 * Real.cos θ :=
    Real.sq_sqrt (by linarith [Real.cos_le_one θ])
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have pθ := Real.sin_sq_add_cos_sq θ
  have hq : ∀ s ∈ Icc (0 : ℝ) 1, dist R.origin (γ s) ^ 2 =
      1 - s * (1 - s) * (2 - 2 * Real.cos θ) := fun s hs => by
    rw [R.sq_norm_localGeodesic (Real.sqrt_nonneg _) hγ hs, h0, h1, hL]
    ring
  have hpoly : ∀ u w : ℝ, Real.sin u * Real.sin w + Real.sin (θ - u) * Real.sin (θ - w) +
      Real.cos θ * (Real.sin u * Real.sin (θ - w) + Real.sin (θ - u) * Real.sin w) =
        Real.sin θ ^ 2 * Real.cos (u - w) := fun u w => by
    rw [Real.sin_sub, Real.sin_sub, Real.cos_sub]
    linear_combination (-(Real.sin u * Real.sin w)) * pθ
  constructor
  · intro φ hφ
    obtain ⟨hf, ht, e₁, e₂⟩ := angleFactor_mul_angleTime hφ hθ hθ'
    refine (sq_eq_sq₀ dist_nonneg zero_le_one).1 ?_
    rw [direction, R.dist_origin_scale hf.le, mul_pow, hq _ ht]
    set F := angleFactor θ φ
    set τ := angleTime θ φ
    have e : F ^ 2 * (1 - τ * (1 - τ) * (2 - 2 * Real.cos θ)) =
        (F * τ) * (F * τ) + (F * (1 - τ)) * (F * (1 - τ)) +
          Real.cos θ * ((F * τ) * (F * (1 - τ)) + (F * (1 - τ)) * (F * τ)) := by ring
    have := hpoly φ φ
    rw [sub_self, Real.cos_zero] at this
    rw [e, e₁, e₂]
    field_simp
    linear_combination this
  · intro φ hφ
    obtain ⟨δ, hδ, hloc⟩ := hγ _ (angleFactor_mul_angleTime hφ hθ hθ').2.1
    have hc : ContinuousWithinAt (angleTime θ) (Icc 0 θ) φ := by
      obtain ⟨hf, -, -, -⟩ := angleFactor_mul_angleTime hφ hθ hθ'
      refine (ContinuousAt.div (by fun_prop) (by fun_prop) fun h => hf.ne' ?_).continuousWithinAt
      rw [angleFactor, h, zero_div]
    obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 hc δ hδ
    refine ⟨η, hη, fun u hu w hw => ?_⟩
    obtain ⟨hfu, htu, u₁, u₂⟩ := angleFactor_mul_angleTime hu.1 hθ hθ'
    obtain ⟨hfw, htw, w₁, w₂⟩ := angleFactor_mul_angleTime hw.1 hθ hθ'
    have hd := hloc _ ⟨htu, hη' hu.1 (mem_ball.1 hu.2)⟩ _ ⟨htw, hη' hw.1 (mem_ball.1 hw.2)⟩
    rw [direction, direction, R.inner_scale hG hfu.le hfw.le, inner, hd, mul_pow, hL, sq_abs,
      hq _ htu, hq _ htw]
    set F := angleFactor θ u
    set F' := angleFactor θ w
    set a := angleTime θ u
    set b := angleTime θ w
    have e : F * F' * ((1 - a * (1 - a) * (2 - 2 * Real.cos θ) +
        (1 - b * (1 - b) * (2 - 2 * Real.cos θ)) - (2 - 2 * Real.cos θ) * (a - b) ^ 2) / 2) =
        (F * a) * (F' * b) + (F * (1 - a)) * (F' * (1 - b)) +
          Real.cos θ * ((F * a) * (F' * (1 - b)) + (F * (1 - a)) * (F' * b)) := by ring
    rw [e, u₁, u₂, w₁, w₂]
    field_simp
    linear_combination hpoly u w

end RadialStructure

end Metric
