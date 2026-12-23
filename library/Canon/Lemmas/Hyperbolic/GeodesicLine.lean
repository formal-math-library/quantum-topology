/-
Images of the vertical line over the origin under the Möbius action on hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Vertical lines and half-circles in the upper half-space

The Poincaré extension of a matrix `!![a, b; c, d]` of `SL(2, ℂ)` sends the vertical line over
`0` onto

* the vertical line over `b / d` if `c = 0` (`image_axis_of_lower_left_eq_zero`),
* the vertical line over `a / c` if `d = 0` (`image_axis_of_lower_right_eq_zero`),
* the half-circle orthogonal to the boundary plane with end points `b / d` and `a / c` otherwise
  (`image_axis_of_ne_zero`),

and every vertical line and every such half-circle arises in this way
(`verticalLine_or_halfCircle_iff`).  The vertical line over `0` is parametrised at unit speed by
`axisPoint`, so each of these sets is the range of an isometric map of the real line
(`exists_isometry_range_eq`); conversely the range of every isometric map of the real line is one
of these sets (`exists_range_eq_image_axis_of_isometry`), since two distinct points lie on one of
them (`exists_image_axis_mem_mem`) and a point is determined by its distances to two points of
the vertical line over `0` when these add up (`eq_of_dist_eq_of_z_eq_zero`).  The fixed points of
an elliptic element of `SL(2, ℂ)` form such a set (`exists_fixedPoints_eq_image_axis`).

All statements are about explicit subsets, so that they can be used below and above the
definition of geodesic lines.
-/

open ComplexConjugate Matrix

namespace Hyperbolic

namespace Geodesic

open UpperHalfSpace

/-- The height of the image of a point under the Poincaré extension. -/
theorem smul_t (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    (g • p).t = p.t / (Complex.normSq (g 1 0 * p.z + g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2) :=
  rfl

/-- The complex coordinate of the image of a point under the Poincaré extension. -/
theorem smul_z (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    (g • p).z = ((g 0 0 * p.z + g 0 1) * conj (g 1 0 * p.z + g 1 1) +
      g 0 0 * conj (g 1 0) * (p.t : ℂ) ^ 2) /
        ((Complex.normSq (g 1 0 * p.z + g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2 : ℝ) : ℂ) :=
  rfl

/-- The determinant condition on the entries of a matrix of `SL(2, ℂ)`. -/
theorem det_eq (g : SpecialLinearGroup (Fin 2) ℂ) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

/-- The height of the image of a point of the vertical line over `0`. -/
theorem smul_t_of_z_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) {p : UpperHalfSpace}
    (hp : p.z = 0) :
    (g • p).t = p.t / (Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2) := by
  rw [smul_t, hp, mul_zero, zero_add]

/-- The complex coordinate of the image of a point of the vertical line over `0`. -/
theorem smul_z_of_z_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) {p : UpperHalfSpace}
    (hp : p.z = 0) :
    (g • p).z = (g 0 1 * conj (g 1 1) + g 0 0 * conj (g 1 0) * (p.t : ℂ) ^ 2) /
      ((Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2 : ℝ) : ℂ) := by
  rw [smul_z, hp, mul_zero, zero_add, mul_zero, zero_add]

/-- The denominator of the Poincaré extension on the vertical line over `0` is positive. -/
theorem denom_pos (g : SpecialLinearGroup (Fin 2) ℂ) {t : ℝ} (ht : 0 < t) :
    0 < Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * t ^ 2 := by
  have h := det_eq g
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      rintro hd
      rw [hc, hd] at h
      simp at h
    have := Complex.normSq_pos.mpr hd
    have := Complex.normSq_nonneg (g 1 0)
    positivity
  · have := Complex.normSq_pos.mpr hc
    have := Complex.normSq_nonneg (g 1 1)
    positivity

/-- A matrix with vanishing lower left entry sends the vertical line over `0` onto the vertical
line over `b / d`. -/
theorem image_axis_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0) :
    (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} = {p | p.z = g 0 1 / g 1 1} := by
  have hdet := det_eq g
  rw [hc, mul_zero, sub_zero] at hdet
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hD : 0 < Complex.normSq (g 1 1) := Complex.normSq_pos.mpr hd
  have hcd : conj (g 1 1) ≠ 0 := (map_ne_zero _).mpr hd
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show (g • p).z = _
    rw [smul_z_of_z_eq_zero g hp, hc]
    simp only [map_zero, mul_zero, zero_mul, add_zero]
    rw [← Complex.mul_conj]
    field_simp
  · intro hq
    refine ⟨mk 0 (q.t * Complex.normSq (g 1 1)) (mul_pos q.t_pos hD), rfl, ?_⟩
    apply UpperHalfSpace.ext
    · rw [smul_z_of_z_eq_zero g rfl, hc]
      simp only [map_zero, mul_zero, zero_mul, add_zero]
      rw [hq, ← Complex.mul_conj]
      field_simp
    · rw [smul_t_of_z_eq_zero g rfl, hc]
      simp only [map_zero, zero_mul, add_zero, mk_t]
      field_simp

/-- A matrix with vanishing lower right entry sends the vertical line over `0` onto the vertical
line over `a / c`. -/
theorem image_axis_of_lower_right_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hd : g 1 1 = 0) :
    (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} = {p | p.z = g 0 0 / g 1 0} := by
  have hdet := det_eq g
  rw [hd, mul_zero, zero_sub] at hdet
  have hc : g 1 0 ≠ 0 := by
    rintro hc
    rw [hc, mul_zero, neg_zero] at hdet
    exact zero_ne_one hdet
  have hC : 0 < Complex.normSq (g 1 0) := Complex.normSq_pos.mpr hc
  have hcc : conj (g 1 0) ≠ 0 := (map_ne_zero _).mpr hc
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show (g • p).z = _
    have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.t_pos.ne'
    rw [smul_z_of_z_eq_zero g hp, hd]
    simp only [map_zero, mul_zero, zero_add, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← Complex.mul_conj]
    field_simp
  · intro hq
    have hqt := q.t_pos
    refine ⟨mk 0 (1 / (q.t * Complex.normSq (g 1 0))) (by positivity), rfl, ?_⟩
    apply UpperHalfSpace.ext
    · rw [smul_z_of_z_eq_zero g rfl, hd]
      have ht : ((q.t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqt.ne'
      simp only [map_zero, mul_zero, zero_add, Complex.ofReal_mul, Complex.ofReal_pow, mk_t,
        Complex.ofReal_div, Complex.ofReal_one]
      rw [hq, ← Complex.mul_conj]
      field_simp
    · rw [smul_t_of_z_eq_zero g rfl, hd]
      simp only [map_zero, zero_add, mk_t]
      field_simp

/-- The algebraic identity behind the image of the vertical line over `0`. -/
theorem axis_point_identity {a b c d T N : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hN : N ≠ 0)
    (hNdef : N = d * conj d + c * conj c * T) :
    (b * conj d + a * conj c * T) / N =
      (b / d + a / c) / 2 + (c * conj c * T / N - 1 / 2) * (a / c - b / d) := by
  field_simp
  rw [hNdef]
  ring

/-- For a matrix with nonzero lower entries, the complex coordinate of the image of a point of
the vertical line over `0`, written from the midpoint of `b / d` and `a / c`. -/
theorem smul_z_axis_eq (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 ≠ 0) (hd : g 1 1 ≠ 0)
    {p : UpperHalfSpace} (hp : p.z = 0) :
    (g • p).z = (g 0 1 / g 1 1 + g 0 0 / g 1 0) / 2 +
      ((Complex.normSq (g 1 0) * p.t ^ 2 /
        (Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2) - 1 / 2 : ℝ) : ℂ) *
        (g 0 0 / g 1 0 - g 0 1 / g 1 1) := by
  rw [smul_z_of_z_eq_zero g hp]
  have hN := (denom_pos g p.t_pos).ne'
  have hN' : ((Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hN
  have h := axis_point_identity (a := g 0 0) (b := g 0 1) (T := (p.t : ℂ) ^ 2) hc hd hN'
    (by push_cast; rw [← Complex.mul_conj, ← Complex.mul_conj])
  rw [h]
  push_cast
  rw [← Complex.mul_conj (g 1 0)]

/-- For a matrix of `SL(2, ℂ)` with nonzero lower entries, the squared distance of `a / c` and
`b / d`. -/
theorem normSq_endpoints_sub (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 ≠ 0)
    (hd : g 1 1 ≠ 0) :
    Complex.normSq (g 0 0 / g 1 0 - g 0 1 / g 1 1) =
      1 / (Complex.normSq (g 1 0) * Complex.normSq (g 1 1)) := by
  have h : g 0 0 / g 1 0 - g 0 1 / g 1 1 = 1 / (g 1 0 * g 1 1) := by
    have hdet := det_eq g
    field_simp
    linear_combination hdet
  rw [h, map_div₀, map_one, map_mul]

/-- A height on the vertical line over `0` with prescribed image parameter: for positive `C`,
`D` and positive `σ`, `τ` of sum `1` there is `t > 0` with `C t² / (D + C t²) = σ`; its image
height `t / (D + C t²)` has square `σ τ / (C D)`. -/
theorem exists_height {C D σ τ : ℝ} (hC : 0 < C) (hD : 0 < D) (hσ : 0 < σ) (hτ : 0 < τ)
    (hστ : σ + τ = 1) :
    ∃ t : ℝ, 0 < t ∧ C * t ^ 2 / (D + C * t ^ 2) = σ ∧
      (t / (D + C * t ^ 2)) ^ 2 = σ * τ / (C * D) := by
  have hT : √(σ * D / (τ * C)) ^ 2 = σ * D / (τ * C) := Real.sq_sqrt (by positivity)
  have hCT : C * (σ * D / (τ * C)) = σ * D / τ := by field_simp
  have hN : D + C * (σ * D / (τ * C)) = D / τ := by
    rw [hCT, eq_div_iff hτ.ne']
    field_simp
    linear_combination hστ
  refine ⟨√(σ * D / (τ * C)), Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
  · rw [hT, hN, hCT]
    field_simp
  · rw [div_pow, hT, hN]
    field_simp

/-- A matrix with nonzero lower entries sends the vertical line over `0` onto the half-circle
orthogonal to the boundary plane with end points `b / d` and `a / c`. -/
theorem image_axis_of_ne_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 ≠ 0)
    (hd : g 1 1 ≠ 0) :
    (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} =
      {p | (∃ s : ℝ, p.z = (g 0 1 / g 1 1 + g 0 0 / g 1 0) / 2 +
          s * (g 0 0 / g 1 0 - g 0 1 / g 1 1)) ∧
        Complex.normSq (p.z - (g 0 1 / g 1 1 + g 0 0 / g 1 0) / 2) + p.t * p.t =
          ‖g 0 0 / g 1 0 - g 0 1 / g 1 1‖ / 2 * (‖g 0 0 / g 1 0 - g 0 1 / g 1 1‖ / 2)} := by
  have hC : 0 < Complex.normSq (g 1 0) := Complex.normSq_pos.mpr hc
  have hD : 0 < Complex.normSq (g 1 1) := Complex.normSq_pos.mpr hd
  have hU := normSq_endpoints_sub g hc hd
  have hr : ‖g 0 0 / g 1 0 - g 0 1 / g 1 1‖ / 2 * (‖g 0 0 / g 1 0 - g 0 1 / g 1 1‖ / 2) =
      Complex.normSq (g 0 0 / g 1 0 - g 0 1 / g 1 1) / 4 := by
    rw [Complex.normSq_eq_norm_sq]
    ring
  rw [hr, hU]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hz := smul_z_axis_eq g hc hd hp
    have ht := smul_t_of_z_eq_zero g hp
    have hN := denom_pos g p.t_pos
    refine ⟨⟨_, hz⟩, ?_⟩
    show Complex.normSq ((g • p).z - _) + (g • p).t * (g • p).t = _
    rw [hz, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_ofReal, hU, ht]
    field_simp
    ring
  · rintro ⟨⟨s, hs⟩, hq⟩
    rw [hs, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_ofReal, hU] at hq
    have hqt := q.t_pos
    have hq' : q.t ^ 2 = (1 / 4 - s * s) / (Complex.normSq (g 1 0) * Complex.normSq (g 1 1)) := by
      field_simp at hq ⊢
      linarith
    have hs2 : 0 < 1 / 4 - s * s := by
      have h1 : 0 < q.t ^ 2 := by positivity
      rw [hq'] at h1
      exact (div_pos_iff_of_pos_right (mul_pos hC hD)).mp h1
    have hσ1 : 0 < s + 1 / 2 := by nlinarith
    have hσ2 : 0 < 1 / 2 - s := by nlinarith
    obtain ⟨t, htpos, ht1, ht2⟩ := exists_height hC hD hσ1 hσ2 (by ring)
    refine ⟨mk 0 t htpos, rfl, ?_⟩
    apply UpperHalfSpace.ext
    · rw [smul_z_axis_eq g hc hd rfl, hs, mk_t, ht1]
      congr 3
      ring
    · have h1 := smul_t_of_z_eq_zero g (p := mk 0 t htpos) rfl
      rw [mk_t] at h1
      have h2 : (g • mk 0 t htpos).t ^ 2 = q.t ^ 2 := by
        rw [h1, ht2, hq']
        ring
      have h3 : 0 < (g • mk 0 t htpos).t := UpperHalfSpace.t_pos _
      exact (pow_left_inj₀ h3.le hqt.le two_ne_zero).mp h2

/-- Composition of the images of a set under two matrices. -/
theorem image_smul_image_smul (g h : SpecialLinearGroup (Fin 2) ℂ) (A : Set UpperHalfSpace) :
    (fun p : UpperHalfSpace => g • p) '' ((fun p : UpperHalfSpace => h • p) '' A) =
      (fun p : UpperHalfSpace => (g * h) • p) '' A := by
  rw [Set.image_image]
  exact Set.image_congr fun p _ => (mul_smul g h p).symm

/-- Every vertical line is the image of the vertical line over `0` under a translation. -/
theorem exists_image_axis_eq_verticalLine (b : ℂ) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} = {p | p.z = b} := by
  refine ⟨⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩
  refine (image_axis_of_lower_left_eq_zero _ (by simp)).trans ?_
  simp

/-- Rescaling the direction by a nonzero real number and changing the sign of the radius do not
change a half-circle. -/
theorem halfCircle_congr {c u u' : ℂ} {r r' μ : ℝ} (hμ : μ ≠ 0) (hu : u' = μ * u)
    (hr : r' * r' = r * r) :
    {p : UpperHalfSpace | (∃ s : ℝ, p.z = c + s * u') ∧
        Complex.normSq (p.z - c) + p.t * p.t = r' * r'} =
      {p | (∃ s : ℝ, p.z = c + s * u) ∧ Complex.normSq (p.z - c) + p.t * p.t = r * r} := by
  ext p
  simp only [Set.mem_ofPred_eq, hr, hu]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    exact ⟨s * μ, by rw [hs]; push_cast; ring⟩
  · rintro ⟨s, hs⟩
    refine ⟨s / μ, ?_⟩
    have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    rw [hs]
    push_cast
    field_simp

/-- Every half-circle orthogonal to the boundary plane is the image of the vertical line over
`0` under a matrix of `SL(2, ℂ)`. -/
theorem exists_image_axis_eq_halfCircle (c u : ℂ) (r : ℝ) (hu : u ≠ 0) (hr : r ≠ 0) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} =
        {p | (∃ s : ℝ, p.z = c + s * u) ∧ Complex.normSq (p.z - c) + p.t * p.t = r * r} := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hrn : 0 < |r| := abs_pos.mpr hr
  have hl : 0 < |r| / ‖u‖ := div_pos hrn hun
  have hw : (2 * (|r| / ‖u‖) : ℝ) * u ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hu
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_eq_mul_self (1 / ((2 * (|r| / ‖u‖) : ℝ) * u))
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact one_div_ne_zero hw hk
  have hdet :
      (c + (|r| / ‖u‖ : ℝ) * u) * k * k - (c - (|r| / ‖u‖ : ℝ) * u) * k * k = 1 := by
    have h1 : (c + (|r| / ‖u‖ : ℝ) * u) * k * k - (c - (|r| / ‖u‖ : ℝ) * u) * k * k =
        ((2 * (|r| / ‖u‖) : ℝ) * u) * (k * k) := by
      push_cast
      ring
    rw [h1, ← hk, mul_one_div_cancel hw]
  refine ⟨⟨!![(c + (|r| / ‖u‖ : ℝ) * u) * k, (c - (|r| / ‖u‖ : ℝ) * u) * k;
      k, k], by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet⟩, ?_⟩
  refine (image_axis_of_ne_zero _ (by simpa using hk0) (by simpa using hk0)).trans ?_
  have e1 : (c - (|r| / ‖u‖ : ℝ) * u) * k / k = c - (|r| / ‖u‖ : ℝ) * u :=
    mul_div_cancel_right₀ _ hk0
  have e2 : (c + (|r| / ‖u‖ : ℝ) * u) * k / k = c + (|r| / ‖u‖ : ℝ) * u :=
    mul_div_cancel_right₀ _ hk0
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, e1, e2]
  have e3 : (c - (|r| / ‖u‖ : ℝ) * u + (c + (|r| / ‖u‖ : ℝ) * u)) / 2 = c := by ring
  have e4 :
      c + (|r| / ‖u‖ : ℝ) * u - (c - (|r| / ‖u‖ : ℝ) * u) = (2 * (|r| / ‖u‖) : ℝ) * u := by
    push_cast
    ring
  rw [e3, e4]
  refine halfCircle_congr (μ := 2 * (|r| / ‖u‖)) (by positivity) rfl ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : 2 * (|r| / ‖u‖) * ‖u‖ / 2 = |r| := by field_simp
  rw [h2, abs_mul_abs_self]

/-- The subsets of the upper half-space that are vertical lines or half-circles orthogonal to the
boundary plane are exactly the images of the vertical line over `0` under `SL(2, ℂ)`. -/
theorem verticalLine_or_halfCircle_iff (L : Set UpperHalfSpace) :
    ((∃ b : ℂ, L = {p | p.z = b}) ∨
      ∃ (c u : ℂ) (r : ℝ), u ≠ 0 ∧ r ≠ 0 ∧
        L = {p | (∃ s : ℝ, p.z = c + s * u) ∧
          Complex.normSq (p.z - c) + p.t * p.t = r * r}) ↔
      ∃ g : SpecialLinearGroup (Fin 2) ℂ,
        L = (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} := by
  constructor
  · rintro (⟨b, rfl⟩ | ⟨c, u, r, hu, hr, rfl⟩)
    · obtain ⟨g, hg⟩ := exists_image_axis_eq_verticalLine b
      exact ⟨g, hg.symm⟩
    · obtain ⟨g, hg⟩ := exists_image_axis_eq_halfCircle c u r hu hr
      exact ⟨g, hg.symm⟩
  · rintro ⟨g, rfl⟩
    by_cases hc : g 1 0 = 0
    · exact Or.inl ⟨_, image_axis_of_lower_left_eq_zero g hc⟩
    by_cases hd : g 1 1 = 0
    · exact Or.inl ⟨_, image_axis_of_lower_right_eq_zero g hd⟩
    have hU := normSq_endpoints_sub g hc hd
    have hu : g 0 0 / g 1 0 - g 0 1 / g 1 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hU
      have := mul_pos (Complex.normSq_pos.mpr hc) (Complex.normSq_pos.mpr hd)
      exact (one_div_pos.mpr this).ne hU
    exact Or.inr ⟨_, _, _, hu, (div_pos (norm_pos_iff.mpr hu) two_pos).ne',
      image_axis_of_ne_zero g hc hd⟩

/-- The point at height `exp s` of the vertical line over `0`. -/
noncomputable def axisPoint (s : ℝ) : UpperHalfSpace :=
  mk 0 (Real.exp s) (Real.exp_pos s)

/-- The points `axisPoint s` run through the vertical line over `0` at unit speed. -/
theorem dist_axisPoint (s s' : ℝ) : dist (axisPoint s) (axisPoint s') = |s - s'| := by
  have h : Real.cosh (dist (axisPoint s) (axisPoint s')) = Real.cosh (s - s') := by
    rw [cosh_dist, Real.cosh_eq, Real.exp_neg, Real.exp_sub]
    simp only [axisPoint, mk_z, mk_t, sub_self, map_zero, zero_add]
    have h1 := (Real.exp_pos s).ne'
    have h2 := (Real.exp_pos s').ne'
    field_simp
    ring
  have h1 := (Real.cosh_le_cosh.mp h.le).antisymm (Real.cosh_le_cosh.mp h.ge)
  rwa [abs_of_nonneg dist_nonneg] at h1

/-- The points `axisPoint s` fill the vertical line over `0`. -/
theorem range_axisPoint : Set.range axisPoint = {p : UpperHalfSpace | p.z = 0} := by
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    rfl
  · intro hp
    exact ⟨Real.log p.t, UpperHalfSpace.ext hp.symm (Real.exp_log p.t_pos)⟩

/-- Every image of the vertical line over `0` under `SL(2, ℂ)` is the range of an isometric map
of the real line. -/
theorem exists_isometry_range_eq (g : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ γ : ℝ → UpperHalfSpace, Isometry γ ∧
      Set.range γ = (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} := by
  refine ⟨fun s => g • axisPoint s, Isometry.of_dist_eq fun s s' => ?_, ?_⟩
  · rw [dist_smul, dist_axisPoint, Real.dist_eq]
  · rw [← range_axisPoint, ← Set.range_comp]
    rfl

/-- The heights on a half-circle orthogonal to the boundary plane are bounded by the radius. -/
theorem t_le_of_mem_halfCircle {c u : ℂ} {r : ℝ} {p : UpperHalfSpace}
    (hp : p ∈ {p : UpperHalfSpace | (∃ s : ℝ, p.z = c + s * u) ∧
      Complex.normSq (p.z - c) + p.t * p.t = r * r}) : p.t ≤ |r| := by
  have h := hp.2
  have h1 := Complex.normSq_nonneg (p.z - c)
  have h2 : p.t * p.t ≤ |r| * |r| := by rw [abs_mul_abs_self]; linarith
  exact (mul_self_le_mul_self_iff p.t_pos.le (abs_nonneg r)).mpr h2

/-- A vertical line is not a half-circle. -/
theorem verticalLine_ne_halfCircle (b c u : ℂ) (r : ℝ) :
    {p : UpperHalfSpace | p.z = b} ≠ {p | (∃ s : ℝ, p.z = c + s * u) ∧
      Complex.normSq (p.z - c) + p.t * p.t = r * r} := by
  intro h
  have h1 : mk b (|r| + 1) (by positivity) ∈ {p : UpperHalfSpace | p.z = b} := rfl
  rw [h] at h1
  have h2 := t_le_of_mem_halfCircle h1
  rw [mk_t] at h2
  linarith

/-- An image of the vertical line over `0` under `SL(2, ℂ)` that contains two distinct points of
that line is equal to it. -/
theorem image_axis_eq_axis_of_two_points (k : SpecialLinearGroup (Fin 2) ℂ)
    {p q : UpperHalfSpace} (hpq : p ≠ q) (hp : p.z = 0) (hq : q.z = 0)
    (hp' : p ∈ (fun p : UpperHalfSpace => k • p) '' {p | p.z = 0})
    (hq' : q ∈ (fun p : UpperHalfSpace => k • p) '' {p | p.z = 0}) :
    (fun p : UpperHalfSpace => k • p) '' {p | p.z = 0} = {p | p.z = 0} := by
  by_cases hc : k 1 0 = 0
  · rw [image_axis_of_lower_left_eq_zero k hc] at hp' ⊢
    rw [← show p.z = k 0 1 / k 1 1 from hp', hp]
  by_cases hd : k 1 1 = 0
  · rw [image_axis_of_lower_right_eq_zero k hd] at hp' ⊢
    rw [← show p.z = k 0 0 / k 1 0 from hp', hp]
  rw [image_axis_of_ne_zero k hc hd] at hp' hq'
  have h1 := hp'.2
  have h2 := hq'.2
  rw [hp] at h1
  rw [hq] at h2
  have h3 : p.t * p.t = q.t * q.t := by linarith
  have h4 : p.t = q.t :=
    (mul_self_inj p.t_pos.le q.t_pos.le).mp h3
  exact absurd (UpperHalfSpace.ext (hp.trans hq.symm) h4) hpq

/-- Two images of the vertical line over `0` under `SL(2, ℂ)` with two distinct common points are
equal. -/
theorem image_axis_eq_of_two_points (g h : SpecialLinearGroup (Fin 2) ℂ)
    {p q : UpperHalfSpace} (hpq : p ≠ q)
    (hp : p ∈ (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0})
    (hq : q ∈ (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0})
    (hp' : p ∈ (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0})
    (hq' : q ∈ (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0}) :
    (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} =
      (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0} := by
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  obtain ⟨q₀, hq₀, rfl⟩ := hq
  have hne : p₀ ≠ q₀ := fun e => hpq (by rw [e])
  have key : ∀ x : UpperHalfSpace, g • x ∈ (fun p : UpperHalfSpace => h • p) '' {p | p.z = 0} →
      x ∈ (fun p : UpperHalfSpace => (g⁻¹ * h) • p) '' {p | p.z = 0} := by
    rintro x ⟨y, hy, hyx⟩
    refine ⟨y, hy, ?_⟩
    show (g⁻¹ * h) • y = x
    have hyx' : h • y = g • x := hyx
    rw [mul_smul, hyx', inv_smul_smul]
  have h1 := image_axis_eq_axis_of_two_points (g⁻¹ * h) hne hp₀ hq₀ (key _ hp') (key _ hq')
  conv_lhs => rw [← h1]
  rw [image_smul_image_smul, mul_inv_cancel_left]

/-- A point with the same distances to two distinct points of the vertical line over `0` as a
point of that line is equal to it. -/
theorem eq_of_dist_eq_of_z_eq_zero {x y a b : UpperHalfSpace} (ha : a.z = 0) (hb : b.z = 0)
    (hy : y.z = 0) (hab : a ≠ b) (h1 : dist x a = dist y a) (h2 : dist x b = dist y b) :
    x = y := by
  have hx := x.t_pos
  have hyt := y.t_pos
  have hat := a.t_pos
  have hbt := b.t_pos
  have hN := Complex.normSq_nonneg x.z
  have e1 := congrArg Real.cosh h1
  have e2 := congrArg Real.cosh h2
  rw [cosh_dist, cosh_dist, ha, hy, sub_zero, sub_zero, map_zero, zero_add] at e1
  rw [cosh_dist, cosh_dist, hb, hy, sub_zero, sub_zero, map_zero, zero_add] at e2
  have f1 : y.t * (Complex.normSq x.z + (x.t - a.t) ^ 2) = x.t * (y.t - a.t) ^ 2 := by
    have e1' := add_left_cancel e1
    field_simp at e1'
    linarith
  have f2 : y.t * (Complex.normSq x.z + (x.t - b.t) ^ 2) = x.t * (y.t - b.t) ^ 2 := by
    have e2' := add_left_cancel e2
    field_simp at e2'
    linarith
  have hne : a.t ≠ b.t := fun h => hab (UpperHalfSpace.ext (ha.trans hb.symm) h)
  have f3 : (y.t - x.t) * ((a.t - b.t) * (a.t + b.t)) = 0 := by nlinarith
  have ht : x.t = y.t := by
    rcases mul_eq_zero.mp f3 with h | h
    · linarith
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · linarith
  have hz : Complex.normSq x.z = 0 := by
    rw [ht] at f1
    have : y.t * Complex.normSq x.z = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  exact UpperHalfSpace.ext ((Complex.normSq_eq_zero.mp hz).trans hy.symm) ht

/-- An isometric map of the real line into the upper half-space whose values at `0` and `1` lie
on the vertical line over `0` has that line as its range. -/
theorem range_eq_axis_of_isometry {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ)
    (h0 : (γ 0).z = 0) (h1 : (γ 1).z = 0) : Set.range γ = {p : UpperHalfSpace | p.z = 0} := by
  obtain ⟨α, hα⟩ : ∃ α, axisPoint α = γ 0 := by
    have : γ 0 ∈ Set.range axisPoint := by rw [range_axisPoint]; exact h0
    exact this
  obtain ⟨β, hβ⟩ : ∃ β, axisPoint β = γ 1 := by
    have : γ 1 ∈ Set.range axisPoint := by rw [range_axisPoint]; exact h1
    exact this
  have hσ : |β - α| = 1 := by
    rw [← dist_axisPoint, hα, hβ, hγ.dist_eq, Real.dist_eq]
    norm_num
  have hne : γ 0 ≠ γ 1 := by
    intro h
    have := hγ.dist_eq 0 1
    rw [h, dist_self, Real.dist_eq] at this
    norm_num at this
  have key : ∀ s : ℝ, γ s = axisPoint (α + (β - α) * s) := by
    intro s
    refine eq_of_dist_eq_of_z_eq_zero h0 h1 rfl hne ?_ ?_
    · rw [hγ.dist_eq, ← hα, dist_axisPoint, Real.dist_eq, sub_zero, add_sub_cancel_left, abs_mul,
        hσ, one_mul]
    · rw [hγ.dist_eq, ← hβ, dist_axisPoint, Real.dist_eq]
      have : α + (β - α) * s - β = (β - α) * (s - 1) := by ring
      rw [this, abs_mul, hσ, one_mul]
  have hσ0 : β - α ≠ 0 := by
    intro h
    rw [h, abs_zero] at hσ
    exact zero_ne_one hσ
  rw [← range_axisPoint]
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (key s).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨(s - α) / (β - α), ?_⟩
    rw [key]
    congr 1
    field_simp
    ring

/-- Two distinct points of the upper half-space lie on a common image of the vertical line over
`0` under `SL(2, ℂ)`: on a vertical line if they lie over the same point of the boundary plane,
and on a half-circle orthogonal to the boundary plane otherwise. -/
theorem exists_image_axis_mem_mem (p q : UpperHalfSpace) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      p ∈ (fun x : UpperHalfSpace => g • x) '' {x | x.z = 0} ∧
        q ∈ (fun x : UpperHalfSpace => g • x) '' {x | x.z = 0} := by
  by_cases hz : p.z = q.z
  · obtain ⟨g, hg⟩ := exists_image_axis_eq_verticalLine p.z
    exact ⟨g, by rw [hg]; exact ⟨rfl, hz.symm⟩⟩
  · have hu : q.z - p.z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hN : 0 < Complex.normSq (q.z - p.z) := Complex.normSq_pos.mpr hu
    set N := Complex.normSq (q.z - p.z) with hNdef
    set s₀ : ℝ := (N + q.t ^ 2 - p.t ^ 2) / (2 * N) with hs₀
    have hR : 0 < s₀ ^ 2 * N + p.t ^ 2 := by
      have := p.t_pos
      positivity
    have hr : √(s₀ ^ 2 * N + p.t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
    obtain ⟨g, hg⟩ := exists_image_axis_eq_halfCircle (p.z + s₀ * (q.z - p.z)) (q.z - p.z)
      (√(s₀ ^ 2 * N + p.t ^ 2)) hu hr
    refine ⟨g, ?_⟩
    rw [hg, Real.mul_self_sqrt hR.le]
    refine ⟨⟨⟨-s₀, by push_cast; ring⟩, ?_⟩, ⟨⟨1 - s₀, by push_cast; ring⟩, ?_⟩⟩
    · have : p.z - (p.z + s₀ * (q.z - p.z)) = ((-s₀ : ℝ) : ℂ) * (q.z - p.z) := by
        push_cast; ring
      rw [this, Complex.normSq_mul, Complex.normSq_ofReal, ← hNdef]
      ring
    · have : q.z - (p.z + s₀ * (q.z - p.z)) = ((1 - s₀ : ℝ) : ℂ) * (q.z - p.z) := by
        push_cast; ring
      rw [this, Complex.normSq_mul, Complex.normSq_ofReal, ← hNdef]
      have hs : s₀ * (2 * N) = N + q.t ^ 2 - p.t ^ 2 := by
        rw [hs₀]
        field_simp
      nlinarith

/-- The range of an isometric map of the real line into the upper half-space is an image of the
vertical line over `0` under `SL(2, ℂ)`. -/
theorem exists_range_eq_image_axis_of_isometry {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      Set.range γ = (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} := by
  obtain ⟨g, ⟨p₀, hp₀, hp⟩, ⟨q₀, hq₀, hq⟩⟩ := exists_image_axis_mem_mem (γ 0) (γ 1)
  have hγ' : Isometry fun s => g⁻¹ • γ s :=
    Isometry.of_dist_eq fun s s' => by rw [dist_smul, hγ.dist_eq]
  have h0 : (g⁻¹ • γ 0).z = 0 := by
    rw [← hp]
    show (g⁻¹ • g • p₀).z = 0
    rw [inv_smul_smul]
    exact hp₀
  have h1 : (g⁻¹ • γ 1).z = 0 := by
    rw [← hq]
    show (g⁻¹ • g • q₀).z = 0
    rw [inv_smul_smul]
    exact hq₀
  refine ⟨g, ?_⟩
  rw [← range_eq_axis_of_isometry hγ' h0 h1, ← Set.range_comp]
  congr 1
  ext s
  simp

/-- The height of the image of a point under an upper triangular matrix of `SL(2, ℂ)`. -/
theorem smul_t_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0)
    (p : UpperHalfSpace) : (g • p).t = p.t / Complex.normSq (g 1 1) := by
  rw [smul_t, hc]
  simp

/-- The complex coordinate of the image of a point under an upper triangular matrix of
`SL(2, ℂ)`. -/
theorem smul_z_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0)
    (p : UpperHalfSpace) : (g • p).z = (g 0 0 * p.z + g 0 1) / g 1 1 := by
  have hdet := det_eq g
  rw [hc, mul_zero, sub_zero] at hdet
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hcd : conj (g 1 1) ≠ 0 := (map_ne_zero _).mpr hd
  rw [smul_z, hc]
  simp only [zero_mul, zero_add, map_zero, mul_zero, add_zero]
  rw [← Complex.mul_conj]
  field_simp

/-- A diagonal matrix of `SL(2, ℂ)` with entries of modulus `1` other than `±1`, an elliptic
element, fixes exactly the points of the vertical line over `0`: it rotates the upper half-space
about that line. -/
theorem fixedPoints_of_diagonal (g : SpecialLinearGroup (Fin 2) ℂ) (h01 : g 0 1 = 0)
    (h10 : g 1 0 = 0) (ha : ‖g 0 0‖ = 1) (ha2 : g 0 0 ^ 2 ≠ 1) :
    {p : UpperHalfSpace | g • p = p} = {p | p.z = 0} := by
  have hdet := det_eq g
  rw [h01, zero_mul, sub_zero] at hdet
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hnd : Complex.normSq (g 1 1) = 1 := by
    have h1 := congrArg Complex.normSq hdet
    rw [map_mul, map_one, Complex.normSq_eq_norm_sq, ha] at h1
    simpa using h1
  have hz : ∀ p : UpperHalfSpace, (g • p).z = g 0 0 ^ 2 * p.z := by
    intro p
    rw [smul_z_of_lower_left_eq_zero g h10, h01, add_zero]
    rw [div_eq_iff hd]
    have : g 0 0 ^ 2 * p.z * g 1 1 = g 0 0 * p.z * (g 0 0 * g 1 1) := by ring
    rw [this, hdet, mul_one]
  have ht : ∀ p : UpperHalfSpace, (g • p).t = p.t := by
    intro p
    rw [smul_t_of_lower_left_eq_zero g h10, hnd, div_one]
  ext p
  constructor
  · intro hp
    have h1 := congrArg UpperHalfSpace.z (show g • p = p from hp)
    rw [hz] at h1
    have h2 : (g 0 0 ^ 2 - 1) * p.z = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) ha2
    · exact h
  · intro hp
    have hp' : p.z = 0 := hp
    exact UpperHalfSpace.ext (by rw [hz, hp', mul_zero]) (ht p)


/-- The entries of a product of two matrices of `SL(2, ℂ)`. -/
theorem mul_entries (g h : SpecialLinearGroup (Fin 2) ℂ) :
    (g * h) 0 0 = g 0 0 * h 0 0 + g 0 1 * h 1 0 ∧ (g * h) 0 1 = g 0 0 * h 0 1 + g 0 1 * h 1 1 ∧
      (g * h) 1 0 = g 1 0 * h 0 0 + g 1 1 * h 1 0 ∧
      (g * h) 1 1 = g 1 0 * h 0 1 + g 1 1 * h 1 1 := by
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two matrices of `SL(2, ℂ)` with the same entries are equal. -/
theorem ext_entries {g h : SpecialLinearGroup (Fin 2) ℂ} (h00 : g 0 0 = h 0 0)
    (h01 : g 0 1 = h 0 1) (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1) : g = h := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- The fixed points of a conjugate: if `g P = P D`, the fixed points of `g` are the images under
`P` of the fixed points of `D`. -/
theorem fixedPoints_of_mul_eq_mul {g P D : SpecialLinearGroup (Fin 2) ℂ} (h : g * P = P * D) :
    {p : UpperHalfSpace | g • p = p} =
      (fun p : UpperHalfSpace => P • p) '' {p | D • p = p} := by
  ext p
  constructor
  · intro hp
    have hp' : g • p = p := hp
    refine ⟨P⁻¹ • p, ?_, smul_inv_smul P p⟩
    show D • P⁻¹ • p = P⁻¹ • p
    have e : D = P⁻¹ * g * P := by rw [mul_assoc, h, inv_mul_cancel_left]
    rw [e, mul_smul, mul_smul, smul_inv_smul, hp']
  · rintro ⟨q, hq, rfl⟩
    have hq' : D • q = q := hq
    show g • P • q = P • q
    rw [← mul_smul, h, mul_smul, hq']

/-- The eigenvalue `u` of an elliptic element with real trace `τ`, `|τ| < 2`: it has modulus
`1`, is not `±1`, is different from its conjugate, and `u + conj u = τ`. -/
theorem exists_eigenvalue {τ : ℂ} (him : τ.im = 0) (hre : |τ.re| < 2) :
    ∃ u : ℂ, u + conj u = τ ∧ u * conj u = 1 ∧ u ≠ conj u ∧ ‖u‖ = 1 ∧ u ^ 2 ≠ 1 := by
  have hs : 0 < 4 - τ.re ^ 2 := by nlinarith [abs_lt.mp hre]
  have hs' : 0 < √(4 - τ.re ^ 2) := Real.sqrt_pos.mpr hs
  have hsq : √(4 - τ.re ^ 2) * √(4 - τ.re ^ 2) = 4 - τ.re ^ 2 := Real.mul_self_sqrt hs.le
  have hn : Complex.normSq ⟨τ.re / 2, √(4 - τ.re ^ 2) / 2⟩ = 1 := by
    rw [Complex.normSq_mk]
    nlinarith
  refine ⟨⟨τ.re / 2, √(4 - τ.re ^ 2) / 2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext
    · simp
    · simp [him]
  · rw [Complex.mul_conj, hn, Complex.ofReal_one]
  · intro h
    have h1 := congrArg Complex.im h
    simp only [Complex.conj_im] at h1
    linarith
  · have h1 := Complex.normSq_eq_norm_sq (⟨τ.re / 2, √(4 - τ.re ^ 2) / 2⟩ : ℂ)
    rw [hn] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1.symm
  · intro h
    rcases sq_eq_one_iff.mp h with h1 | h1
    · have h2 := congrArg Complex.im h1
      simp only [Complex.one_im] at h2
      linarith
    · have h2 := congrArg Complex.im h1
      simp only [Complex.neg_im, Complex.one_im, neg_zero] at h2
      linarith

/-- If an invertible matrix has columns that are eigenvectors of `g` for eigenvalues `u` and
`conj u` of modulus `1` other than `±1`, then the fixed points of `g` in the upper half-space
form an image of the vertical line over `0` under `SL(2, ℂ)`. -/
theorem exists_fixedPoints_eq_of_eigenvectors (g : SpecialLinearGroup (Fin 2) ℂ)
    {u x₁ y₁ x₂ y₂ : ℂ} (hu1 : u * conj u = 1) (hn : ‖u‖ = 1) (hu2 : u ^ 2 ≠ 1)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (e1 : g 0 0 * x₁ + g 0 1 * y₁ = u * x₁) (e2 : g 1 0 * x₁ + g 1 1 * y₁ = u * y₁)
    (e3 : g 0 0 * x₂ + g 0 1 * y₂ = conj u * x₂) (e4 : g 1 0 * x₂ + g 1 1 * y₂ = conj u * y₂) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ,
      {p : UpperHalfSpace | g • p = p} = (fun p : UpperHalfSpace => P • p) '' {p | p.z = 0} := by
  obtain ⟨ε, hε⟩ := IsAlgClosed.exists_pow_nat_eq (x₁ * y₂ - x₂ * y₁) two_pos
  have hε0 : ε ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hε
    exact hdet hε.symm
  let P : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![x₁ / ε, x₂ / ε; y₁ / ε, y₂ / ε], by
      rw [Matrix.det_fin_two_of]
      field_simp
      rw [hε]⟩
  let D : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![u, 0; 0, conj u], by rw [Matrix.det_fin_two_of, mul_zero, sub_zero, hu1]⟩
  have P00 : P 0 0 = x₁ / ε := rfl
  have P01 : P 0 1 = x₂ / ε := rfl
  have P10 : P 1 0 = y₁ / ε := rfl
  have P11 : P 1 1 = y₂ / ε := rfl
  have D00 : D 0 0 = u := rfl
  have D01 : D 0 1 = 0 := rfl
  have D10 : D 1 0 = 0 := rfl
  have D11 : D 1 1 = conj u := rfl
  have h : g * P = P * D := by
    obtain ⟨a00, a01, a10, a11⟩ := mul_entries g P
    obtain ⟨b00, b01, b10, b11⟩ := mul_entries P D
    refine ext_entries ?_ ?_ ?_ ?_
    · rw [a00, b00, P00, P10, P01, D00, D10, mul_zero, add_zero, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div, e1, mul_comm u, mul_div_right_comm]
    · rw [a01, b01, P01, P11, P00, D01, D11, mul_zero, zero_add, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div, e3, mul_comm (conj u), mul_div_right_comm]
    · rw [a10, b10, P00, P10, P11, D00, D10, mul_zero, add_zero, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div, e2, mul_comm u, mul_div_right_comm]
    · rw [a11, b11, P01, P11, P10, D01, D11, mul_zero, zero_add, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div, e4, mul_comm (conj u), mul_div_right_comm]
  exact ⟨P, by rw [fixedPoints_of_mul_eq_mul h, fixedPoints_of_diagonal D D01 D10 hn hu2]⟩

/-- The fixed points in the upper half-space of an elliptic element of `SL(2, ℂ)`, a matrix with
real trace of absolute value less than `2`, form an image of the vertical line over `0` under
`SL(2, ℂ)`: the axis of the rotation. -/
theorem exists_fixedPoints_eq_image_axis (g : SpecialLinearGroup (Fin 2) ℂ)
    (him : (g 0 0 + g 1 1).im = 0) (hre : |(g 0 0 + g 1 1).re| < 2) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ,
      {p : UpperHalfSpace | g • p = p} = (fun p : UpperHalfSpace => P • p) '' {p | p.z = 0} := by
  obtain ⟨u, hsum, hprod, hne, hn, hu2⟩ := exists_eigenvalue him hre
  have hdet := det_eq g
  have hq : u * u = (g 0 0 + g 1 1) * u - 1 := by rw [← hsum]; linear_combination -hprod
  have hq' : conj u * conj u = (g 0 0 + g 1 1) * conj u - 1 := by
    rw [← hsum]; linear_combination -hprod
  by_cases hc : g 1 0 = 0
  · by_cases hb : g 0 1 = 0
    · rw [hb, zero_mul, sub_zero] at hdet
      have h1 : (g 0 0 - u) * (g 0 0 - conj u) = 0 := by
        linear_combination (-(g 0 0)) * hsum + hprod - hdet
      have ha : ‖g 0 0‖ = 1 ∧ g 0 0 ^ 2 ≠ 1 := by
        rcases mul_eq_zero.mp h1 with h2 | h2
        · rw [sub_eq_zero.mp h2]
          exact ⟨hn, hu2⟩
        · rw [sub_eq_zero.mp h2]
          refine ⟨by rw [RCLike.norm_conj, hn], fun h3 => hu2 ?_⟩
          have h4 := congrArg conj h3
          rwa [map_pow, Complex.conj_conj, map_one] at h4
      exact ⟨1, by rw [fixedPoints_of_diagonal g hb hc ha.1 ha.2]; simp⟩
    · refine exists_fixedPoints_eq_of_eigenvectors g (x₁ := g 0 1) (y₁ := u - g 0 0)
        (x₂ := g 0 1) (y₂ := conj u - g 0 0) hprod hn hu2 ?_ (by ring) ?_ (by ring) ?_
      · have : g 0 1 * (conj u - g 0 0) - g 0 1 * (u - g 0 0) = g 0 1 * (conj u - u) := by ring
        rw [this]
        exact mul_ne_zero hb (sub_ne_zero.mpr (Ne.symm hne))
      · linear_combination -hdet - hq
      · linear_combination -hdet - hq'
  · refine exists_fixedPoints_eq_of_eigenvectors g (x₁ := u - g 1 1) (y₁ := g 1 0)
      (x₂ := conj u - g 1 1) (y₂ := g 1 0) hprod hn hu2 ?_ ?_ (by ring) ?_ (by ring)
    · have : (u - g 1 1) * g 1 0 - (conj u - g 1 1) * g 1 0 = (u - conj u) * g 1 0 := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr hne) hc
    · linear_combination -hdet - hq
    · linear_combination -hdet - hq'

end Geodesic

end Hyperbolic
