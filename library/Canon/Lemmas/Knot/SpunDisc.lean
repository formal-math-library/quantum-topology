/-
The disc in the four-ball swept by a knot that is symmetric in a plane.
-/
import Canon.Lemmas.Knot.AdaptedSliceChart
import Canon.Lemmas.Knot.ConcordanceSlice
import Canon.Lemmas.Knot.SliceCoords
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Knot.SliceSum
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Symmetric knots bound discs in the four-ball

Let `K` be a knot of `ℝ³` that is symmetric in the plane `x₀ = 0` and crosses this plane in two
points.  One half of `K` is an arc in the half-space `x₀ ≥ 0` with its end points on the plane.
Rotating this arc about the plane through the upper half-space `x₃ ≥ 0` of `ℝ⁴` sweeps a smooth
disc whose boundary, in the hyperplane `x₃ = 0`, is `K`.  The conformal map of the half-space
onto the unit ball carries the disc to a slice surface of genus zero of the knot `K` of the
three-sphere.  Such a knot is the connected sum of a knot with its mirror image; this is the
classical proof that these sums are slice.

The knot is given by a profile: a smooth curve `P` in `ℝ³` with `P₀ > 0` such that
`K` has the parametrization `s ↦ (P₀(cos s) sin s, P₁(cos s), P₂(cos s))`.  The disc is then
the set of the points `(P₀(a) b, P₁(a), P₂(a), P₀(a) d)` with `(a, b, d)` on the upper half of
the unit sphere.

## Main definitions and results

* `Knot.halfSpaceToBall`, `Knot.ballToHalfSpace`: the conformal map of the half-space `x₃ ≥ 0`
  of `ℝ⁴` onto the closed unit ball without a point, and its inverse; on the hyperplane
  `x₃ = 0` it is the inverse stereographic projection (`Knot.halfSpaceToBall_eq_stereoInv`).
* `Knot.exists_chart_halfSpaceToBall`: charts of `ℝ⁴` adapted to the ball and to the image of a
  surface of the half-space, from coordinates of the half-space along the surface.
* `Knot.spunDisc`: the disc swept by a profile.
* `Knot.spunPoint_inj`, `Knot.exists_nhds_spunDisc`: the spun disc is embedded.
* `Knot.isOfType_spunDisc`: its image in the ball is a closed disc.
* `Knot.spunDisc_inter_sphere`: its image in the ball meets the unit sphere in the knot.
* `Knot.exists_chart_spunDisc_of_sin`, `Knot.exists_chart_spunDisc_pole`: adapted charts.
* `Knot.isSliceSurface_spunDisc`: the image of the spun disc is a slice surface of genus zero.
* `Knot.IsConnectedSum.exists_isSliceSurface_of_mirror_reverse`,
  `Knot.IsConnectedSum.sliceGenus_eq_zero_of_mirror_reverse`: every connected sum of a knot of
  `ℝ³` with its reversed mirror image bounds a slice surface of genus zero, the spun disc of its
  symmetric position, so its slice genus is zero.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Metric Set

namespace Knot


/-! ### The conformal map of the half-space onto the ball -/

/-- The conformal map of the upper half-space `x₃ ≥ 0` of `ℝ⁴` onto the closed unit ball without
the pole `(0, 0, 0, 1)`: the point `p` goes to `(2p₀, 2p₁, 2p₂, ‖p‖² - 1) / (‖p‖² + 2p₃ + 1)`.  On
the hyperplane `x₃ = 0` it is the inverse stereographic projection. -/
noncomputable def halfSpaceToBall (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (‖p‖ ^ 2 + 2 * p 3 + 1)⁻¹ • !₂[2 * p 0, 2 * p 1, 2 * p 2, ‖p‖ ^ 2 - 1]

/-- The inverse of `halfSpaceToBall`: the point `x` goes to
`(2x₀, 2x₁, 2x₂, 1 - ‖x‖²) / (‖x‖² - 2x₃ + 1)`. -/
noncomputable def ballToHalfSpace (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (‖x‖ ^ 2 - 2 * x 3 + 1)⁻¹ • !₂[2 * x 0, 2 * x 1, 2 * x 2, 1 - ‖x‖ ^ 2]

/-- The denominator of `halfSpaceToBall` is positive above the hyperplane `x₃ = -1`. -/
theorem halfSpaceToBall_den_pos {p : EuclideanSpace ℝ (Fin 4)} (hp : -1 < p 3) :
    0 < ‖p‖ ^ 2 + 2 * p 3 + 1 := by
  rw [norm_sq_eq_sum_four]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2),
    sq_pos_of_pos (by linarith : 0 < p 3 + 1)]

/-- The denominator of `ballToHalfSpace` is positive below the hyperplane `x₃ = 1`. -/
theorem ballToHalfSpace_den_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 < 1) :
    0 < ‖x‖ ^ 2 - 2 * x 3 + 1 := by
  rw [norm_sq_eq_sum_four]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
    sq_pos_of_pos (by linarith : 0 < 1 - x 3)]

/-- The squared norm of `halfSpaceToBall p`. -/
theorem norm_sq_halfSpaceToBall {p : EuclideanSpace ℝ (Fin 4)} (hp : -1 < p 3) :
    ‖halfSpaceToBall p‖ ^ 2 = 1 - 4 * p 3 / (‖p‖ ^ 2 + 2 * p 3 + 1) := by
  have hden := halfSpaceToBall_den_pos hp
  have hN := norm_sq_eq_sum_four p
  rw [norm_sq_eq_sum_four]
  simp only [halfSpaceToBall, PiLp.smul_apply, smul_eq_mul]
  simp
  field_simp
  nlinarith [hN]

/-- Above the hyperplane `x₃ = -1`, a point is carried into the closed unit ball exactly when it
lies in the half-space `x₃ ≥ 0`. -/
theorem halfSpaceToBall_mem_closedBall_iff {p : EuclideanSpace ℝ (Fin 4)} (hp : -1 < p 3) :
    halfSpaceToBall p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ 0 ≤ p 3 := by
  have hden := halfSpaceToBall_den_pos hp
  rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one, norm_sq_halfSpaceToBall hp]
  constructor
  · intro h
    have h1 : 0 ≤ 4 * p 3 / (‖p‖ ^ 2 + 2 * p 3 + 1) := by linarith
    have h2 := (div_nonneg_iff.1 h1)
    rcases h2 with h2 | h2
    · linarith [h2.1]
    · linarith [h2.2]
  · intro h
    have h1 : 0 ≤ 4 * p 3 / (‖p‖ ^ 2 + 2 * p 3 + 1) := div_nonneg (by linarith) hden.le
    linarith

/-- Above the hyperplane `x₃ = -1`, a point is carried to the unit sphere exactly when it lies
on the hyperplane `x₃ = 0`. -/
theorem halfSpaceToBall_mem_sphere_iff {p : EuclideanSpace ℝ (Fin 4)} (hp : -1 < p 3) :
    halfSpaceToBall p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ p 3 = 0 := by
  have hden := halfSpaceToBall_den_pos hp
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    have h1 := norm_sq_halfSpaceToBall hp
    rw [h] at h1
    have h2 : 4 * p 3 / (‖p‖ ^ 2 + 2 * p 3 + 1) = 0 := by linarith
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · linarith
    · linarith
  · intro h
    have h1 := norm_sq_halfSpaceToBall hp
    rw [h] at h1
    have h2 : ‖halfSpaceToBall p‖ ^ 2 = 1 := by simpa using h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- `ballToHalfSpace` is a left inverse of `halfSpaceToBall` above the hyperplane `x₃ = -1`. -/
theorem ballToHalfSpace_halfSpaceToBall {p : EuclideanSpace ℝ (Fin 4)} (hp : -1 < p 3) :
    ballToHalfSpace (halfSpaceToBall p) = p := by
  have hden := halfSpaceToBall_den_pos hp
  have hN := norm_sq_halfSpaceToBall hp
  have h3 : halfSpaceToBall p 3 = (‖p‖ ^ 2 - 1) / (‖p‖ ^ 2 + 2 * p 3 + 1) := by
    simp [halfSpaceToBall, div_eq_inv_mul]
  have h0 : halfSpaceToBall p 0 = 2 * p 0 / (‖p‖ ^ 2 + 2 * p 3 + 1) := by
    simp [halfSpaceToBall, div_eq_inv_mul]
  have h1 : halfSpaceToBall p 1 = 2 * p 1 / (‖p‖ ^ 2 + 2 * p 3 + 1) := by
    simp [halfSpaceToBall, div_eq_inv_mul]
  have h2 : halfSpaceToBall p 2 = 2 * p 2 / (‖p‖ ^ 2 + 2 * p 3 + 1) := by
    simp [halfSpaceToBall, div_eq_inv_mul]
  have hD : ‖p‖ ^ 2 = (‖p‖ ^ 2 + 2 * p 3 + 1) - 2 * p 3 - 1 := by ring
  generalize ‖p‖ ^ 2 + 2 * p 3 + 1 = D at hden hN h3 h0 h1 h2 hD
  have hne : D ≠ 0 := hden.ne'
  have hd : ‖halfSpaceToBall p‖ ^ 2 - 2 * halfSpaceToBall p 3 + 1 = 4 / D := by
    rw [hN, h3, hD]
    field_simp
    ring
  unfold ballToHalfSpace
  rw [hd, hN]
  ext i
  fin_cases i
  · simp [h0]
    field_simp
    ring
  · simp [h1]
    field_simp
    ring
  · simp [h2]
    field_simp
    ring
  · simp
    field_simp

/-- `halfSpaceToBall` carries the points above the hyperplane `x₃ = -1` below the hyperplane
`x₃ = 1`. -/
theorem halfSpaceToBall_apply_three_lt {p : EuclideanSpace ℝ (Fin 4)} (hp : -1 < p 3) :
    halfSpaceToBall p 3 < 1 := by
  have hden := halfSpaceToBall_den_pos hp
  have h3 : halfSpaceToBall p 3 = (‖p‖ ^ 2 - 1) / (‖p‖ ^ 2 + 2 * p 3 + 1) := by
    simp [halfSpaceToBall, div_eq_inv_mul]
  rw [h3, div_lt_one hden]
  linarith

/-- The coordinates are smooth functions on `ℝ⁴`. -/
theorem contDiff_apply_four (i : Fin 4) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => p i :=
  (contDiff_euclidean (n := ∞)).1 contDiff_id i

/-- The squared norm is a smooth function on `ℝ⁴`. -/
theorem contDiff_norm_sq_four :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => ‖p‖ ^ 2 :=
  contDiff_norm_sq ℝ

/-- `halfSpaceToBall` is smooth above the hyperplane `x₃ = -1`. -/
theorem contDiffOn_halfSpaceToBall :
    ContDiffOn ℝ ∞ halfSpaceToBall {p : EuclideanSpace ℝ (Fin 4) | -1 < p 3} := by
  have hp3 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => p 3 := contDiff_apply_four 3
  have hden : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) => (‖p‖ ^ 2 + 2 * p 3 + 1)⁻¹)
      {p : EuclideanSpace ℝ (Fin 4) | -1 < p 3} :=
    ((contDiff_norm_sq_four.add (contDiff_const.mul hp3)).add contDiff_const).contDiffOn.inv
      fun p hp => (halfSpaceToBall_den_pos hp).ne'
  have hvec : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) =>
      (!₂[2 * p 0, 2 * p 1, 2 * p 2, ‖p‖ ^ 2 - 1] : EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.mul (contDiff_apply_four 0)
    · exact contDiff_const.mul (contDiff_apply_four 1)
    · exact contDiff_const.mul (contDiff_apply_four 2)
    · exact contDiff_norm_sq_four.sub contDiff_const
  exact hden.smul hvec.contDiffOn

/-- `ballToHalfSpace` is smooth below the hyperplane `x₃ = 1`. -/
theorem contDiffOn_ballToHalfSpace :
    ContDiffOn ℝ ∞ ballToHalfSpace {x : EuclideanSpace ℝ (Fin 4) | x 3 < 1} := by
  have hp3 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => p 3 := contDiff_apply_four 3
  have hden : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) => (‖p‖ ^ 2 - 2 * p 3 + 1)⁻¹)
      {p : EuclideanSpace ℝ (Fin 4) | p 3 < 1} :=
    ((contDiff_norm_sq_four.sub (contDiff_const.mul hp3)).add contDiff_const).contDiffOn.inv
      fun p hp => (ballToHalfSpace_den_pos hp).ne'
  have hvec : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) =>
      (!₂[2 * p 0, 2 * p 1, 2 * p 2, 1 - ‖p‖ ^ 2] : EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.mul (contDiff_apply_four 0)
    · exact contDiff_const.mul (contDiff_apply_four 1)
    · exact contDiff_const.mul (contDiff_apply_four 2)
    · exact contDiff_const.sub contDiff_norm_sq_four
  exact hden.smul hvec.contDiffOn

/-- The half-space above the hyperplane `x₃ = -1` is open. -/
theorem isOpen_setOf_neg_one_lt_apply_three :
    IsOpen {p : EuclideanSpace ℝ (Fin 4) | -1 < p 3} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (3 : Fin 4)).continuous

/-- The half-space below the hyperplane `x₃ = 1` is open. -/
theorem isOpen_setOf_apply_three_lt_one :
    IsOpen {x : EuclideanSpace ℝ (Fin 4) | x 3 < 1} :=
  isOpen_lt (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const

/-- The derivative of `halfSpaceToBall` at a point above the hyperplane `x₃ = -1` is
injective. -/
theorem injective_fderiv_halfSpaceToBall {p : EuclideanSpace ℝ (Fin 4)} (hp : -1 < p 3) :
    Function.Injective (fderiv ℝ halfSpaceToBall p) := by
  have hf : DifferentiableAt ℝ halfSpaceToBall p :=
    (contDiffOn_halfSpaceToBall.contDiffAt
      (isOpen_setOf_neg_one_lt_apply_three.mem_nhds hp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ ballToHalfSpace (halfSpaceToBall p) :=
    (contDiffOn_ballToHalfSpace.contDiffAt (isOpen_setOf_apply_three_lt_one.mem_nhds
      (halfSpaceToBall_apply_three_lt hp))).differentiableAt (by simp)
  have hev : (ballToHalfSpace ∘ halfSpaceToBall) =ᶠ[𝓝 p] id := by
    filter_upwards [isOpen_setOf_neg_one_lt_apply_three.mem_nhds hp] with q hq
    exact ballToHalfSpace_halfSpaceToBall hq
  have h1 : fderiv ℝ (ballToHalfSpace ∘ halfSpaceToBall) p
      = (fderiv ℝ ballToHalfSpace (halfSpaceToBall p)).comp (fderiv ℝ halfSpaceToBall p) :=
    fderiv_comp p hg hf
  have h2 : fderiv ℝ (ballToHalfSpace ∘ halfSpaceToBall) p
      = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [hev.fderiv_eq]
    exact fderiv_id
  intro u v huv
  have h3 : (fderiv ℝ ballToHalfSpace (halfSpaceToBall p)) (fderiv ℝ halfSpaceToBall p u)
      = (fderiv ℝ ballToHalfSpace (halfSpaceToBall p)) (fderiv ℝ halfSpaceToBall p v) := by
    rw [huv]
  have h4 : ∀ w,
      (fderiv ℝ ballToHalfSpace (halfSpaceToBall p)) (fderiv ℝ halfSpaceToBall p w) = w := by
    intro w
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L w)
      (h1.symm.trans h2)
    simpa using this
  rw [h4, h4] at h3
  exact h3

/-- On the hyperplane `x₃ = 0`, the map `halfSpaceToBall` is the inverse stereographic
projection. -/
theorem halfSpaceToBall_eq_stereoInv (y : EuclideanSpace ℝ (Fin 3)) :
    halfSpaceToBall !₂[y 0, y 1, y 2, 0] = (stereoInv y : EuclideanSpace ℝ (Fin 4)) := by
  have hN : ‖(!₂[y 0, y 1, y 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq_sum_four, norm_sq_eq_sum_three]
    simp
  rw [stereoInv_coe]
  unfold halfSpaceToBall stereoVec
  rw [hN]
  simp

/-! ### The disc swept by a symmetric knot -/

/-- The point `(P₀(a) b, P₁(a), P₂(a), P₀(a) d)` of `ℝ⁴`, for a curve `P` in `ℝ³`. -/
noncomputable def spunPoint (P : ℝ → EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[P a 0 * b, P a 1, P a 2, P a 0 * d]

/-- The disc in the half-space `x₃ ≥ 0` of `ℝ⁴` swept by the profile `P`: the points
`(P₀(a) b, P₁(a), P₂(a), P₀(a) d)` with `(a, b, d)` on the upper half of the unit sphere.  Its
points on the hyperplane `x₃ = 0` form the curve `s ↦ (P₀(cos s) sin s, P₁(cos s), P₂(cos s))`,
which is symmetric in the plane `x₀ = 0`, and the disc is swept by rotating one half of this
curve about that plane through the half-space. -/
def spunDisc (P : ℝ → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | ∃ a b d : ℝ, a ^ 2 + b ^ 2 + d ^ 2 = 1 ∧ 0 ≤ d ∧ p = spunPoint P a b d}

section Spun

variable {P : ℝ → EuclideanSpace ℝ (Fin 3)} {r : ℝ}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

theorem spunPoint_apply_three (P : ℝ → EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) :
    spunPoint P a b d 3 = P a 0 * d := rfl

/-- The first coordinate of a point of the unit sphere lies between `-1` and `1`. -/
theorem mem_Icc_of_sq_add_sq_add_sq {a b d : ℝ} (h : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    a ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg (a + 1), sq_nonneg (a - 1)]

/-- The points of the spun disc lie in the half-space `x₃ ≥ 0`. -/
theorem spunDisc_subset (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0) :
    spunDisc P ⊆ {p | 0 ≤ p 3} := by
  rintro p ⟨a, b, d, h, hd, rfl⟩
  exact mul_nonneg (hpos a (mem_Icc_of_sq_add_sq_add_sq h)).le hd

/-- The parametrization of the spun disc by the upper half of the unit sphere is injective. -/
theorem spunPoint_inj (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2])
    {a b d a' b' d' : ℝ} (h : a ^ 2 + b ^ 2 + d ^ 2 = 1) (h' : a' ^ 2 + b' ^ 2 + d' ^ 2 = 1)
    (he : spunPoint P a b d = spunPoint P a' b' d') : a = a' ∧ b = b' ∧ d = d' := by
  have ha := mem_Icc_of_sq_add_sq_add_sq h
  have ha' := mem_Icc_of_sq_add_sq_add_sq h'
  have e0 : P a 0 * b = P a' 0 * b' := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) he
  have e1 : P a 1 = P a' 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) he
  have e2 : P a 2 = P a' 2 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) he
  have e3 : P a 0 * d = P a' 0 * d' := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 3) he
  have hp := hpos a ha
  have hp' := hpos a' ha'
  have hsq : (P a 0 * Real.sqrt (1 - a ^ 2)) ^ 2 = (P a' 0 * Real.sqrt (1 - a' ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg b, sq_nonneg d]),
      Real.sq_sqrt (by nlinarith [sq_nonneg b', sq_nonneg d'])]
    have h1 : 1 - a ^ 2 = b ^ 2 + d ^ 2 := by linarith
    have h2 : 1 - a' ^ 2 = b' ^ 2 + d' ^ 2 := by linarith
    rw [h1, h2]
    linear_combination (P a 0 * b + P a' 0 * b') * e0 + (P a 0 * d + P a' 0 * d') * e3
  have hrt : P a 0 * Real.sqrt (1 - a ^ 2) = P a' 0 * Real.sqrt (1 - a' ^ 2) :=
    (sq_eq_sq₀ (mul_nonneg hp.le (Real.sqrt_nonneg _)) (mul_nonneg hp'.le (Real.sqrt_nonneg _))).1
      hsq
  have hKK : K 0 (Real.arccos a) = K 0 (Real.arccos a') := by
    rw [hK, hK, Real.cos_arccos ha.1 ha.2, Real.cos_arccos ha'.1 ha'.2, Real.sin_arccos,
      Real.sin_arccos, hrt, e1, e2]
  obtain ⟨-, k, hk⟩ := K.injective hKK
  have hk0 : k = 0 := by
    have h1 := Real.arccos_nonneg a
    have h2 := Real.arccos_le_pi a
    have h3 := Real.arccos_nonneg a'
    have h4 := Real.arccos_le_pi a'
    have hpi := Real.pi_pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  rw [hk0] at hk
  have hs : Real.arccos a = Real.arccos a' := by simpa [sub_eq_zero] using hk
  have haa : a = a' := by
    rw [← Real.cos_arccos ha.1 ha.2, ← Real.cos_arccos ha'.1 ha'.2, hs]
  subst haa
  exact ⟨rfl, mul_left_cancel₀ hp.ne' e0, mul_left_cancel₀ hp.ne' e3⟩

/-- The upper half of the unit sphere of `ℝ³` is compact. -/
theorem isCompact_upperHemisphere :
    IsCompact {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧ 0 ≤ q.2.2} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) ?_ ?_
  · have h1 : IsClosed {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ q.2.2} := isClosed_le continuous_const (by fun_prop)
    exact h1.inter h2
  · rintro ⟨a, b, d⟩ ⟨h, -⟩
    simp only at h
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;>
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg (a + 1), sq_nonneg (a - 1),
        sq_nonneg (b + 1), sq_nonneg (b - 1), sq_nonneg (d + 1), sq_nonneg (d - 1)]

/-- The profile, cut off outside `[-1, 1]`, is continuous. -/
theorem continuous_clamp (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) :
    Continuous fun a : ℝ => P (max (-1) (min 1 a)) := by
  refine hP.continuousOn.comp_continuous (by fun_prop) fun a => ⟨?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · exact lt_of_le_of_lt (max_le (by linarith) (min_le_left _ _)) hr

theorem clamp_eq {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : max (-1) (min 1 a) = a := by
  rw [min_eq_right ha.2, max_eq_right ha.1]

/-- A point of `ℝ⁴` depends continuously on its coordinates. -/
theorem continuous_vec_four {T : Type*} [TopologicalSpace T] {f₀ f₁ f₂ f₃ : T → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous fun t => (!₂[f₀ t, f₁ t, f₂ t, f₃ t] : EuclideanSpace ℝ (Fin 4)) := by
  fun_prop

/-- The parametrization of the spun disc extends to a continuous map of `ℝ³`. -/
theorem exists_continuous_spunPoint (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) :
    ∃ f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4), Continuous f ∧
      ∀ a b d : ℝ, a ∈ Icc (-1 : ℝ) 1 → f (a, b, d) = spunPoint P a b d := by
  refine ⟨fun q => spunPoint (fun a => P (max (-1) (min 1 a))) q.1 q.2.1 q.2.2, ?_, ?_⟩
  · have hc := continuous_clamp hr hP
    have hc0 : Continuous fun q : ℝ × ℝ × ℝ => P (max (-1) (min 1 q.1)) 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (hc.comp continuous_fst)
    have hc1 : Continuous fun q : ℝ × ℝ × ℝ => P (max (-1) (min 1 q.1)) 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (hc.comp continuous_fst)
    have hc2 : Continuous fun q : ℝ × ℝ × ℝ => P (max (-1) (min 1 q.1)) 2 :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hc.comp continuous_fst)
    exact continuous_vec_four (hc0.mul (continuous_fst.comp continuous_snd)) hc1 hc2
      (hc0.mul (continuous_snd.comp continuous_snd))
  · intro a b d ha
    simp only [spunPoint, clamp_eq ha]

/-- **The spun disc is embedded**: a point of the spun disc near the point with parameters
`(a₁, b₁, d₁)` has parameters near `(a₁, b₁, d₁)`. -/
theorem exists_nhds_spunDisc (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2])
    {a₁ b₁ d₁ : ℝ} (h₁ : a₁ ^ 2 + b₁ ^ 2 + d₁ ^ 2 = 1)
    {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (a₁, b₁, d₁)) :
    ∃ W ∈ 𝓝 (spunPoint P a₁ b₁ d₁), ∀ x ∈ spunDisc P ∩ W, ∃ a b d : ℝ,
      (a, b, d) ∈ U ∧ a ^ 2 + b ^ 2 + d ^ 2 = 1 ∧ 0 ≤ d ∧ x = spunPoint P a b d := by
  obtain ⟨f, hfc, hfH⟩ := exists_continuous_spunPoint hr hP
  have hC : IsCompact ({q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧ 0 ≤ q.2.2} \
      interior U) :=
    isCompact_upperHemisphere.diff isOpen_interior
  refine ⟨(f '' ({q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧ 0 ≤ q.2.2} \
      interior U))ᶜ, (hC.image hfc).isClosed.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨⟨a, b, d⟩, ⟨⟨hq, -⟩, hqU⟩, he⟩
    rw [hfH a b d (mem_Icc_of_sq_add_sq_add_sq hq)] at he
    obtain ⟨rfl, rfl, rfl⟩ := spunPoint_inj hpos hK hq h₁ he
    exact hqU (mem_interior_iff_mem_nhds.2 hU)
  · rintro x ⟨⟨a, b, d, h, hd, rfl⟩, hxW⟩
    refine ⟨a, b, d, ?_, h, hd, rfl⟩
    by_contra hnot
    exact hxW ⟨(a, b, d), ⟨⟨h, hd⟩, fun hi => hnot (interior_subset hi)⟩,
      hfH a b d (mem_Icc_of_sq_add_sq_add_sq h)⟩

/-- The third coordinate of a point of the spun disc is above `-1`. -/
theorem neg_one_lt_spunPoint_apply_three (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0) {a b d : ℝ}
    (h : a ^ 2 + b ^ 2 + d ^ 2 = 1) (hd : 0 ≤ d) : -1 < spunPoint P a b d 3 :=
  lt_of_lt_of_le (by norm_num)
    (mul_nonneg (hpos a (mem_Icc_of_sq_add_sq_add_sq h)).le hd)

/-- The parametrization of the image of the spun disc in the ball by the closed unit disc of the
complex plane: `a + b i ↦ halfSpaceToBall (P₀(a) b, P₁(a), P₂(a), P₀(a) √(1 - a² - b²))`. -/
noncomputable def spunDiscMap (P : ℝ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  halfSpaceToBall (spunPoint P z.re z.im (Real.sqrt (1 - z.re ^ 2 - z.im ^ 2)))

theorem re_sq_add_im_sq_le {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg z]

theorem sq_add_sq_add_sq_sqrt {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    z.re ^ 2 + z.im ^ 2 + Real.sqrt (1 - z.re ^ 2 - z.im ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by linarith [re_sq_add_im_sq_le hz])]
  ring

/-- The parametrization by the closed unit disc is injective. -/
theorem injOn_spunDiscMap (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2]) :
    InjOn (spunDiscMap P) (closedBall (0 : ℂ) 1) := by
  intro z hz z' hz' he
  have h := sq_add_sq_add_sq_sqrt hz
  have h' := sq_add_sq_add_sq_sqrt hz'
  have he' := congrArg ballToHalfSpace he
  simp only [spunDiscMap] at he'
  rw [ballToHalfSpace_halfSpaceToBall
      (neg_one_lt_spunPoint_apply_three hpos h (Real.sqrt_nonneg _)),
    ballToHalfSpace_halfSpaceToBall
      (neg_one_lt_spunPoint_apply_three hpos h' (Real.sqrt_nonneg _))] at he'
  obtain ⟨e1, e2, -⟩ := spunPoint_inj hpos hK h h' he'
  exact Complex.ext e1 e2

/-- The closed unit disc parametrizes the image of the spun disc in the ball. -/
theorem spunDiscMap_image_closedBall :
    spunDiscMap P '' closedBall (0 : ℂ) 1 = halfSpaceToBall '' spunDisc P := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z.re, z.im, _, sq_add_sq_add_sq_sqrt hz, Real.sqrt_nonneg _, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨a, b, d, h, hd, rfl⟩, rfl⟩
    refine ⟨⟨a, b⟩, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one, Complex.sq_norm,
        Complex.normSq_apply]
      nlinarith [sq_nonneg d]
    · have : Real.sqrt (1 - a ^ 2 - b ^ 2) = d := by
        rw [show 1 - a ^ 2 - b ^ 2 = d ^ 2 by linarith, Real.sqrt_sq hd]
      simp only [spunDiscMap, this]

/-- The parametrization by the closed unit disc is continuous. -/
theorem continuousOn_spunDiscMap (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0) :
    ContinuousOn (spunDiscMap P) (closedBall (0 : ℂ) 1) := by
  obtain ⟨f, hfc, hfH⟩ := exists_continuous_spunPoint hr hP
  have hg : Continuous fun z : ℂ => f (z.re, z.im, Real.sqrt (1 - z.re ^ 2 - z.im ^ 2)) := by
    refine hfc.comp ?_
    fun_prop
  have hmaps : MapsTo (fun z : ℂ => f (z.re, z.im, Real.sqrt (1 - z.re ^ 2 - z.im ^ 2)))
      (closedBall (0 : ℂ) 1) {p : EuclideanSpace ℝ (Fin 4) | -1 < p 3} := by
    intro z hz
    have h := sq_add_sq_add_sq_sqrt hz
    show -1 < f (z.re, z.im, Real.sqrt (1 - z.re ^ 2 - z.im ^ 2)) 3
    rw [hfH _ _ _ (mem_Icc_of_sq_add_sq_add_sq h)]
    exact neg_one_lt_spunPoint_apply_three hpos h (Real.sqrt_nonneg _)
  refine (contDiffOn_halfSpaceToBall.continuousOn.comp hg.continuousOn hmaps).congr ?_
  intro z hz
  have h := sq_add_sq_add_sq_sqrt hz
  simp only [spunDiscMap, Function.comp, hfH _ _ _ (mem_Icc_of_sq_add_sq_add_sq h)]

/-- The closed unit disc of the complex plane is homeomorphic to the image of the spun disc in
the ball. -/
noncomputable def spunDiscHomeomorph (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2]) :
    closedBall (0 : ℂ) 1 ≃ₜ ↥(halfSpaceToBall '' spunDisc P) :=
  (Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.Set.imageOfInjOn (spunDiscMap P) (closedBall 0 1) (injOn_spunDiscMap hpos hK)))
    ((continuousOn_iff_continuous_domRestrict.1
      (continuousOn_spunDiscMap hr hP hpos)).subtype_mk _)).trans
    (Homeomorph.setCongr spunDiscMap_image_closedBall)

/-- The image of the spun disc in the ball is a disc: a surface of genus zero with one boundary
circle and no punctures. -/
theorem isOfType_spunDisc (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2]) :
    Surface.IsOfType ↥(halfSpaceToBall '' spunDisc P) 0 1 0 :=
  Surface.isOfType_closedBall_complex.of_homeomorph (spunDiscHomeomorph hr hP hpos hK)

/-- The image of the spun disc in the ball meets the unit sphere exactly in the knot. -/
theorem spunDisc_inter_sphere (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2]) :
    halfSpaceToBall '' spunDisc P ∩ sphere 0 1 = Subtype.val '' K.toSphere.carrier := by
  have key : ∀ s : ℝ, halfSpaceToBall (spunPoint P (Real.cos s) (Real.sin s) 0)
      = (K.toSphere 0 s : EuclideanSpace ℝ (Fin 4)) := by
    intro s
    rw [Link.toSphere_apply, ← halfSpaceToBall_eq_stereoInv, hK]
    simp [spunPoint]
  ext x
  constructor
  · rintro ⟨⟨p, ⟨a, b, d, h, hd, rfl⟩, rfl⟩, hx⟩
    have hp := hpos a (mem_Icc_of_sq_add_sq_add_sq h)
    have h3 := (halfSpaceToBall_mem_sphere_iff
      (neg_one_lt_spunPoint_apply_three hpos h hd)).1 hx
    rw [spunPoint_apply_three] at h3
    have hd0 : d = 0 := by
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hp.ne'
      · exact h4
    subst hd0
    have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
      have : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have hz0 : (⟨a, b⟩ : ℂ) ≠ 0 := by
      intro h0
      rw [h0] at hz
      simp at hz
    have hc : Real.cos (Complex.arg ⟨a, b⟩) = a := by
      rw [Complex.cos_arg hz0, hz, div_one]
    have hs : Real.sin (Complex.arg ⟨a, b⟩) = b := by
      rw [Complex.sin_arg, hz, div_one]
    refine ⟨K.toSphere 0 (Complex.arg ⟨a, b⟩), Link.apply_mem_carrier _ _ _, ?_⟩
    rw [← key, hc, hs]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hy
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    refine ⟨⟨_, ⟨Real.cos s, Real.sin s, 0, ?_, le_rfl, rfl⟩, key s⟩, (K.toSphere 0 s).2⟩
    have := Real.sin_sq_add_cos_sq s
    nlinarith

end Spun


/-- A map into `ℝ⁴` whose coordinates are differentiable at a point is differentiable there, and
the coordinates of its derivative are the derivatives of its coordinates. -/
theorem exists_hasFDerivAt_of_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 4)} {L : Fin 4 → E →L[ℝ] ℝ} {x : E}
    (h : ∀ i, HasFDerivAt (fun y => f y i) (L i) x) :
    ∃ B : E →L[ℝ] EuclideanSpace ℝ (Fin 4), HasFDerivAt f B x ∧ ∀ u i, B u i = L i u := by
  refine ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L), ?_, ?_⟩
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    exact h i
  · intro u i
    rfl

/-- **Charts of the ball from coordinates of the half-space.**  Let `D` be a subset of the
half-space `x₃ ≥ 0` of `ℝ⁴` and `Γ` a smooth map of `ℝ⁴` near `y₀` with injective derivative at
`y₀` such that, near `y₀`, the point `Γ y` lies in the half-space exactly when `0 ≤ y₀`, the map
`Γ` carries the half-plane `0 ≤ y₀`, `y₂ = y₃ = 0` into `D`, and every point of `D` near `Γ y₀`
is the image of a point of the plane `y₂ = y₃ = 0` near `y₀`.  Then there is a chart of `ℝ⁴` at
the image of `Γ y₀` in the ball, smooth in both directions, that carries the closed unit ball
onto the half-space `0 ≤ y₀` and the image of `D` onto the half-plane `0 ≤ y₀`, `y₂ = y₃ = 0`. -/
theorem exists_chart_halfSpaceToBall {D : Set (EuclideanSpace ℝ (Fin 4))}
    (hD : D ⊆ {p | 0 ≤ p 3})
    {Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {V : Set (EuclideanSpace ℝ (Fin 4))} (hV : IsOpen V) {y₀ : EuclideanSpace ℝ (Fin 4)}
    (hy₀ : y₀ ∈ V) (hΓ : ContDiffOn ℝ ∞ Γ V)
    {B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hB : HasFDerivAt Γ B y₀)
    (hBinj : Function.Injective B) (h3 : -1 < Γ y₀ 3)
    (h₁ : ∀ᶠ y in 𝓝 y₀, (0 ≤ Γ y 3 ↔ 0 ≤ y 0))
    (h₂ : ∀ᶠ y in 𝓝 y₀, 0 ≤ y 0 → y 2 = 0 → y 3 = 0 → Γ y ∈ D)
    (h₃ : ∀ N ∈ 𝓝 y₀, ∃ W ∈ 𝓝 (Γ y₀), ∀ x ∈ D ∩ W, ∃ y ∈ N, y 2 = 0 ∧ y 3 = 0 ∧ Γ y = x) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      halfSpaceToBall (Γ y₀) ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ halfSpaceToBall '' D) =
        φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  have hV' : IsOpen (V ∩ Γ ⁻¹' {p : EuclideanSpace ℝ (Fin 4) | -1 < p 3}) :=
    hΓ.continuousOn.isOpen_inter_preimage hV isOpen_setOf_neg_one_lt_apply_three
  have hy₀' : y₀ ∈ V ∩ Γ ⁻¹' {p : EuclideanSpace ℝ (Fin 4) | -1 < p 3} := ⟨hy₀, h3⟩
  have hΓ' : ContDiffOn ℝ ∞ (fun y => halfSpaceToBall (Γ y))
      (V ∩ Γ ⁻¹' {p : EuclideanSpace ℝ (Fin 4) | -1 < p 3}) :=
    contDiffOn_halfSpaceToBall.comp (hΓ.mono inter_subset_left) fun y hy => hy.2
  have hdiff : DifferentiableAt ℝ halfSpaceToBall (Γ y₀) :=
    (contDiffOn_halfSpaceToBall.contDiffAt
      (isOpen_setOf_neg_one_lt_apply_three.mem_nhds h3)).differentiableAt (by simp)
  have hB' : HasFDerivAt (fun y => halfSpaceToBall (Γ y))
      ((fderiv ℝ halfSpaceToBall (Γ y₀)).comp B) y₀ :=
    hdiff.hasFDerivAt.comp y₀ hB
  have hinj : Function.Injective ((fderiv ℝ halfSpaceToBall (Γ y₀)).comp B) :=
    (injective_fderiv_halfSpaceToBall h3).comp hBinj
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofInjectiveEndo
      (((fderiv ℝ halfSpaceToBall (Γ y₀)).comp B :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) hinj).toContinuousLinearEquiv
  have hA : (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      = (fderiv ℝ halfSpaceToBall (Γ y₀)).comp B :=
    ContinuousLinearMap.ext fun u => rfl
  rw [← hA] at hB'
  refine Capping.exists_chart_of_coords hV' hy₀' hΓ' hB' ?_ ?_ ?_ ?_
  · rintro x ⟨p, hp, rfl⟩
    exact (halfSpaceToBall_mem_closedBall_iff (lt_of_lt_of_le (by norm_num) (hD hp))).2 (hD hp)
  · filter_upwards [hV'.mem_nhds hy₀', h₁] with y hy hy1
    rw [halfSpaceToBall_mem_closedBall_iff hy.2, hy1]
  · filter_upwards [h₂] with y hy h0 h2 h3
    exact ⟨_, hy h0 h2 h3, rfl⟩
  · intro N hN
    obtain ⟨W, hW, hWD⟩ := h₃ N hN
    have hcont : ContinuousAt ballToHalfSpace (halfSpaceToBall (Γ y₀)) :=
      (contDiffOn_ballToHalfSpace.contDiffAt (isOpen_setOf_apply_three_lt_one.mem_nhds
        (halfSpaceToBall_apply_three_lt h3))).continuousAt
    refine ⟨ballToHalfSpace ⁻¹' W, hcont.preimage_mem_nhds ?_, ?_⟩
    · rw [ballToHalfSpace_halfSpaceToBall h3]
      exact hW
    · rintro x ⟨⟨p, hp, rfl⟩, hxW⟩
      have hp3 : -1 < p 3 := lt_of_lt_of_le (by norm_num) (hD hp)
      have hpW : p ∈ W := by
        have := hxW
        rwa [mem_preimage, ballToHalfSpace_halfSpaceToBall hp3] at this
      obtain ⟨y, hyN, hy2, hy3, hyp⟩ := hWD p ⟨hp, hpW⟩
      exact ⟨y, hyN, hy2, hy3, by rw [hyp]⟩

/-! ### Coordinates of the half-space along the spun disc -/

/-- A nonzero vector of `ℝ³` and two suitable further vectors are linearly independent. -/
theorem exists_complement_pair {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ∃ m₁ m₂ : EuclideanSpace ℝ (Fin 3), ∀ t a b : ℝ, t • v + a • m₁ + b • m₂ = 0 →
      t = 0 ∧ a = 0 ∧ b = 0 := by
  classical
  obtain ⟨m₁, hm₁, h₁⟩ := exists_ne_zero_forall_inner_eq_zero ({v} : Finset _)
    (by simp [finrank_euclideanSpace])
  obtain ⟨m₂, hm₂, h₂⟩ := exists_ne_zero_forall_inner_eq_zero ({v, m₁} : Finset _)
    (lt_of_le_of_lt Finset.card_le_two (by simp [finrank_euclideanSpace]))
  have hvm₁ : ⟪v, m₁⟫_ℝ = 0 := h₁ v (by simp)
  have hvm₂ : ⟪v, m₂⟫_ℝ = 0 := h₂ v (by simp)
  have hmm : ⟪m₁, m₂⟫_ℝ = 0 := h₂ m₁ (by simp)
  refine ⟨m₁, m₂, fun t a b h => ?_⟩
  have e1 : t = 0 := by
    have h' := congrArg (fun z => ⟪z, v⟫_ℝ) h
    simp only [inner_add_left, inner_smul_left, real_inner_comm v m₁, real_inner_comm v m₂, hvm₁,
      hvm₂, inner_zero_left, mul_zero, add_zero, RCLike.conj_to_real] at h'
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact h0
    · exact absurd (inner_self_eq_zero.1 h0) hv
  have e2 : a = 0 := by
    have h' := congrArg (fun z => ⟪z, m₁⟫_ℝ) h
    simp only [inner_add_left, inner_smul_left, hvm₁, real_inner_comm m₁ m₂, hmm,
      inner_zero_left, mul_zero, add_zero, zero_add, RCLike.conj_to_real] at h'
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact h0
    · exact absurd (inner_self_eq_zero.1 h0) hm₁
  have e3 : b = 0 := by
    have h' := congrArg (fun z => ⟪z, m₂⟫_ℝ) h
    simp only [inner_add_left, inner_smul_left, hvm₂, hmm,
      inner_zero_left, mul_zero, add_zero, zero_add, RCLike.conj_to_real] at h'
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact h0
    · exact absurd (inner_self_eq_zero.1 h0) hm₂
  exact ⟨e1, e2, e3⟩

/-- The derivative of a real function of one coordinate of `ℝ⁴`. -/
theorem hasFDerivAt_comp_apply_four {g : ℝ → ℝ} {g' : ℝ} (i : Fin 4)
    (y : EuclideanSpace ℝ (Fin 4)) (hg : HasDerivAt g g' (y i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => g (y i))
      (g' • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) y :=
  hg.comp_hasFDerivAt y (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt

/-- The curve `k` of `ℝ³`, moved along two vectors: a parametrization of a neighbourhood of the
curve by the parameter `y₁` of the curve and the two coordinates `y₂`, `y₃`. -/
noncomputable def spunTube (k : ℝ → EuclideanSpace ℝ (Fin 3)) (m₁ m₂ : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  k (y 1) i + y 2 * m₁ i + y 3 * m₂ i

/-- Coordinates of `ℝ⁴` along the surface swept by the curve `k` of the hyperplane `x₃ = 0` when
it is rotated about the plane `x₀ = x₃ = 0`: the neighbourhood of the curve parametrized by
`spunTube` is rotated by the angle `y₀`, in the direction given by the sign `ε`. -/
noncomputable def spunCoords (ε : ℝ) (k : ℝ → EuclideanSpace ℝ (Fin 3))
    (m₁ m₂ : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[spunTube k m₁ m₂ 0 y * Real.cos (y 0), spunTube k m₁ m₂ 1 y, spunTube k m₁ m₂ 2 y,
    ε * (spunTube k m₁ m₂ 0 y * Real.sin (y 0))]

section Coords

variable {k : ℝ → EuclideanSpace ℝ (Fin 3)} {m₁ m₂ : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}

theorem contDiff_spunTube (hk : ContDiff ℝ ∞ k) (i : Fin 3) :
    ContDiff ℝ ∞ (spunTube k m₁ m₂ i) := by
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => k (y 1) i :=
    ((contDiff_euclidean (n := ∞)).1 hk i).comp (contDiff_apply_four 1)
  exact (h1.add ((contDiff_apply_four 2).mul contDiff_const)).add
    ((contDiff_apply_four 3).mul contDiff_const)

theorem contDiff_spunCoords (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (spunCoords ε k m₁ m₂) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_spunTube hk 0).mul (Real.contDiff_cos.comp (contDiff_apply_four 0))
  · exact contDiff_spunTube hk 1
  · exact contDiff_spunTube hk 2
  · exact contDiff_const.mul
      ((contDiff_spunTube hk 0).mul (Real.contDiff_sin.comp (contDiff_apply_four 0)))

theorem hasFDerivAt_spunTube (hk : ContDiff ℝ ∞ k) (i : Fin 3) (y : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (spunTube k m₁ m₂ i)
      (deriv k (y 1) i • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        + m₁ i • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        + m₂ i • (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) y := by
  have hkd : HasDerivAt k (deriv k (y 1)) (y 1) := (hk.differentiable (by simp) (y 1)).hasDerivAt
  have hki : HasDerivAt (fun t => k t i) (deriv k (y 1) i) (y 1) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (y 1) hkd
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => k (y 1) i)
      (deriv k (y 1) i • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) y :=
    hasFDerivAt_comp_apply_four 1 y hki
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 2 * m₁ i)
      (m₁ i • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) y :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.mul_const (m₁ i)
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 3 * m₂ i)
      (m₂ i • (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) y :=
    (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.mul_const (m₂ i)
  exact (h1.add h2).add h3

/-- The coordinates `spunCoords` have an injective derivative at every point where the curve is
off the plane `x₀ = 0`. -/
theorem exists_hasFDerivAt_spunCoords (hk : ContDiff ℝ ∞ k) (hε : ε ≠ 0)
    (y : EuclideanSpace ℝ (Fin 4))
    (hm : ∀ t a b : ℝ, t • deriv k (y 1) + a • m₁ + b • m₂ = 0 → t = 0 ∧ a = 0 ∧ b = 0)
    (h0 : spunTube k m₁ m₂ 0 y ≠ 0) :
    ∃ B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
      HasFDerivAt (spunCoords ε k m₁ m₂) B y ∧ Function.Injective B := by
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => Real.cos (y 0))
      (-Real.sin (y 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) y :=
    hasFDerivAt_comp_apply_four 0 y (Real.hasDerivAt_cos (y 0))
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => Real.sin (y 0))
      (Real.cos (y 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) y :=
    hasFDerivAt_comp_apply_four 0 y (Real.hasDerivAt_sin (y 0))
  have hc := fun i : Fin 3 => hasFDerivAt_spunTube (m₁ := m₁) (m₂ := m₂) hk i y
  obtain ⟨B, hB, hBi⟩ := exists_hasFDerivAt_of_apply (f := spunCoords ε k m₁ m₂)
    (L := ![_, _, _, _]) (x := y) (by
      intro i
      fin_cases i
      · exact (hc 0).mul hcos
      · exact hc 1
      · exact hc 2
      · exact ((hc 0).mul hsin).const_mul ε)
  refine ⟨B, hB, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro u hu
  have e0 := hBi u 0
  have e1 := hBi u 1
  have e2 := hBi u 2
  have e3 := hBi u 3
  rw [hu] at e0 e1 e2 e3
  simp at e0 e1 e2 e3
  have hCS := Real.sin_sq_add_cos_sq (y 0)
  have e3' : spunTube k m₁ m₂ 0 y * (Real.cos (y 0) * u 0)
      + Real.sin (y 0) * (deriv k (y 1) 0 * u 1 + m₁ 0 * u 2 + m₂ 0 * u 3) = 0 := by
    have : ε * (spunTube k m₁ m₂ 0 y * (Real.cos (y 0) * u 0)
      + Real.sin (y 0) * (deriv k (y 1) 0 * u 1 + m₁ 0 * u 2 + m₂ 0 * u 3)) = 0 := by
      linear_combination -e3
    exact (mul_eq_zero.1 this).resolve_left hε
  have hw : deriv k (y 1) 0 * u 1 + m₁ 0 * u 2 + m₂ 0 * u 3 = 0 := by
    linear_combination (-(Real.cos (y 0))) * e0 + Real.sin (y 0) * e3'
      - (deriv k (y 1) 0 * u 1 + m₁ 0 * u 2 + m₂ 0 * u 3) * hCS
  have hu0 : u 0 = 0 := by
    have : spunTube k m₁ m₂ 0 y * u 0 = 0 := by
      linear_combination Real.sin (y 0) * e0 + Real.cos (y 0) * e3'
        - (spunTube k m₁ m₂ 0 y * u 0) * hCS
    exact (mul_eq_zero.1 this).resolve_left h0
  have hδ : u 1 • deriv k (y 1) + u 2 • m₁ + u 3 • m₂ = 0 := by
    ext i
    fin_cases i
    · simp
      linarith
    · simp
      linarith
    · simp
      linarith
  obtain ⟨h1, h2, h3⟩ := hm _ _ _ hδ
  ext i
  fin_cases i
  · exact hu0
  · exact h1
  · exact h2
  · exact h3

end Coords

/-- A point of `ℝ⁴` depends continuously on its coordinates, at a point. -/
theorem continuousAt_vec_four {T : Type*} [TopologicalSpace T] {f₀ f₁ f₂ f₃ : T → ℝ} {t : T}
    (h₀ : ContinuousAt f₀ t) (h₁ : ContinuousAt f₁ t) (h₂ : ContinuousAt f₂ t)
    (h₃ : ContinuousAt f₃ t) :
    ContinuousAt (fun t => (!₂[f₀ t, f₁ t, f₂ t, f₃ t] : EuclideanSpace ℝ (Fin 4))) t := by
  fun_prop

section Spun

variable {P : ℝ → EuclideanSpace ℝ (Fin 3)} {r : ℝ}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **Adapted charts of the spun disc away from the axis.**  The image of the spun disc in the
ball has an adapted chart at the point with parameters `(cos σ₁, ε sin σ₁ cos θ₁, sin σ₁ sin θ₁)`,
where `0 < σ₁ < π`, `0 ≤ θ₁ < π` and `ε = ± 1`: a point of the disc off the plane of symmetry,
inside the ball (`θ₁ > 0`) or on the knot (`θ₁ = 0`). -/
theorem exists_chart_spunDisc_of_sin (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2])
    {σ₁ θ₁ ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hσ0 : 0 < σ₁) (hσπ : σ₁ < Real.pi)
    (hθ0 : 0 ≤ θ₁) (hθπ : θ₁ < Real.pi) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      halfSpaceToBall (spunPoint P (Real.cos σ₁) (ε * Real.sin σ₁ * Real.cos θ₁)
        (Real.sin σ₁ * Real.sin θ₁)) ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ halfSpaceToBall '' spunDisc P) =
        φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hsin : 0 < Real.sin σ₁ := Real.sin_pos_of_pos_of_lt_pi hσ0 hσπ
  have hcosε : ∀ t : ℝ, Real.cos (ε * t) = Real.cos t := by
    intro t
    rcases hε with rfl | rfl <;> simp
  have hsinε : ∀ t : ℝ, Real.sin (ε * t) = ε * Real.sin t := by
    intro t
    rcases hε with rfl | rfl <;> simp
  have hk : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  obtain ⟨m₁, m₂, hm⟩ := exists_complement_pair (K.deriv_ne_zero 0 (ε * σ₁))
  have hPpos : 0 < P (Real.cos σ₁) 0 := hpos _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have htube : ∀ i, spunTube (K 0) m₁ m₂ i !₂[θ₁, ε * σ₁, 0, 0] = K 0 (ε * σ₁) i := by
    intro i
    simp [spunTube]
  have hK0 : K 0 (ε * σ₁) 0 = P (Real.cos σ₁) 0 * (ε * Real.sin σ₁) := by
    rw [hK, hcosε, hsinε]
    rfl
  have hκ : 0 < ε * spunTube (K 0) m₁ m₂ 0 !₂[θ₁, ε * σ₁, 0, 0] := by
    rw [htube, hK0]
    have : ε * (P (Real.cos σ₁) 0 * (ε * Real.sin σ₁)) = P (Real.cos σ₁) 0 * Real.sin σ₁ := by
      linear_combination (P (Real.cos σ₁) 0 * Real.sin σ₁) * hε2
    rw [this]
    positivity
  obtain ⟨B, hB, hBinj⟩ := exists_hasFDerivAt_spunCoords (ε := ε) (m₁ := m₁) (m₂ := m₂) hk hε0
    !₂[θ₁, ε * σ₁, 0, 0] (by simpa using hm) (by
      intro h
      rw [h] at hκ
      simp at hκ)
  have hΓ0 : spunCoords ε (K 0) m₁ m₂ !₂[θ₁, ε * σ₁, 0, 0]
      = spunPoint P (Real.cos σ₁) (ε * Real.sin σ₁ * Real.cos θ₁)
        (Real.sin σ₁ * Real.sin θ₁) := by
    ext i
    fin_cases i
    · show spunTube (K 0) m₁ m₂ 0 !₂[θ₁, ε * σ₁, 0, 0] * Real.cos θ₁
        = P (Real.cos σ₁) 0 * (ε * Real.sin σ₁ * Real.cos θ₁)
      rw [htube, hK0]
      ring
    · show spunTube (K 0) m₁ m₂ 1 !₂[θ₁, ε * σ₁, 0, 0] = P (Real.cos σ₁) 1
      rw [htube, hK, hcosε]
      rfl
    · show spunTube (K 0) m₁ m₂ 2 !₂[θ₁, ε * σ₁, 0, 0] = P (Real.cos σ₁) 2
      rw [htube, hK, hcosε]
      rfl
    · show ε * (spunTube (K 0) m₁ m₂ 0 !₂[θ₁, ε * σ₁, 0, 0] * Real.sin θ₁)
        = P (Real.cos σ₁) 0 * (Real.sin σ₁ * Real.sin θ₁)
      rw [htube, hK0]
      linear_combination (P (Real.cos σ₁) 0 * Real.sin σ₁ * Real.sin θ₁) * hε2
  have hev1 : ∀ᶠ y in 𝓝 (!₂[θ₁, ε * σ₁, 0, 0] : EuclideanSpace ℝ (Fin 4)),
      0 < ε * spunTube (K 0) m₁ m₂ 0 y :=
    (continuous_const.mul (contDiff_spunTube hk 0).continuous).continuousAt.eventually
      (lt_mem_nhds hκ)
  have hev2 : ∀ᶠ y in 𝓝 (!₂[θ₁, ε * σ₁, 0, 0] : EuclideanSpace ℝ (Fin 4)),
      -Real.pi < y 0 ∧ y 0 < Real.pi := by
    have h1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) => y 0)
        (!₂[θ₁, ε * σ₁, 0, 0] : EuclideanSpace ℝ (Fin 4)) :=
      (contDiff_apply_four 0).continuous.continuousAt
    exact h1.eventually (Ioo_mem_nhds (by
      show -Real.pi < θ₁
      linarith [Real.pi_pos]) hθπ)
  have hev3 : ∀ᶠ y in 𝓝 (!₂[θ₁, ε * σ₁, 0, 0] : EuclideanSpace ℝ (Fin 4)),
      0 < ε * Real.sin (y 1) := by
    have h1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) => ε * Real.sin (y 1))
        (!₂[θ₁, ε * σ₁, 0, 0] : EuclideanSpace ℝ (Fin 4)) :=
      (continuous_const.mul
        (Real.continuous_sin.comp (contDiff_apply_four 1).continuous)).continuousAt
    refine h1.eventually (lt_mem_nhds ?_)
    show 0 < ε * Real.sin (ε * σ₁)
    rw [hsinε]
    have : ε * (ε * Real.sin σ₁) = Real.sin σ₁ := by linear_combination Real.sin σ₁ * hε2
    rw [this]
    exact hsin
  rw [← hΓ0]
  refine exists_chart_halfSpaceToBall (spunDisc_subset hpos) isOpen_univ (mem_univ _)
    (contDiff_spunCoords hk).contDiffOn hB hBinj ?_ ?_ ?_ ?_
  · show -1 < ε * (spunTube (K 0) m₁ m₂ 0 !₂[θ₁, ε * σ₁, 0, 0] * Real.sin θ₁)
    have h1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ.le
    nlinarith [mul_nonneg hκ.le h1]
  · filter_upwards [hev1, hev2] with y h1 h2
    show 0 ≤ ε * (spunTube (K 0) m₁ m₂ 0 y * Real.sin (y 0)) ↔ 0 ≤ y 0
    constructor
    · intro h
      by_contra hneg
      rw [not_le] at hneg
      have := Real.sin_neg_of_neg_of_neg_pi_lt hneg h2.1
      nlinarith
    · intro h
      have := Real.sin_nonneg_of_nonneg_of_le_pi h h2.2.le
      nlinarith [mul_nonneg h1.le this]
  · filter_upwards [hev2, hev3] with y h2 h3 hy0 hy2 hy3
    refine ⟨Real.cos (y 1), Real.sin (y 1) * Real.cos (y 0), ε * Real.sin (y 1) * Real.sin (y 0),
      ?_, ?_, ?_⟩
    · have e1 := Real.sin_sq_add_cos_sq (y 1)
      have e0 := Real.sin_sq_add_cos_sq (y 0)
      linear_combination (Real.sin (y 1) ^ 2 * Real.sin (y 0) ^ 2) * hε2
        + Real.sin (y 1) ^ 2 * e0 + e1
    · exact mul_nonneg h3.le (Real.sin_nonneg_of_nonneg_of_le_pi hy0 h2.2.le)
    · have hT : ∀ i, spunTube (K 0) m₁ m₂ i y = K 0 (y 1) i := by
        intro i
        simp [spunTube, hy2, hy3]
      ext i
      fin_cases i
      · show spunTube (K 0) m₁ m₂ 0 y * Real.cos (y 0)
          = P (Real.cos (y 1)) 0 * (Real.sin (y 1) * Real.cos (y 0))
        rw [hT, hK]
        simp
        ring
      · show spunTube (K 0) m₁ m₂ 1 y = P (Real.cos (y 1)) 1
        rw [hT, hK]
        rfl
      · show spunTube (K 0) m₁ m₂ 2 y = P (Real.cos (y 1)) 2
        rw [hT, hK]
        rfl
      · show ε * (spunTube (K 0) m₁ m₂ 0 y * Real.sin (y 0))
          = P (Real.cos (y 1)) 0 * (ε * Real.sin (y 1) * Real.sin (y 0))
        rw [hT, hK]
        simp
        ring
  · intro N hN
    have hρ₁ : Real.sqrt (1 - Real.cos σ₁ ^ 2) = Real.sin σ₁ := by
      rw [show 1 - Real.cos σ₁ ^ 2 = Real.sin σ₁ ^ 2 by linarith [Real.sin_sq_add_cos_sq σ₁],
        Real.sqrt_sq hsin.le]
    have hinvc : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
        (!₂[Real.arccos (ε * q.2.1 / Real.sqrt (1 - q.1 ^ 2)), ε * Real.arccos q.1, 0, 0] :
          EuclideanSpace ℝ (Fin 4)))
        (Real.cos σ₁, ε * Real.sin σ₁ * Real.cos θ₁, Real.sin σ₁ * Real.sin θ₁) := by
      refine continuousAt_vec_four ?_ ?_ continuousAt_const continuousAt_const
      · refine Real.continuous_arccos.continuousAt.comp ?_
        refine ContinuousAt.div ?_ ?_ ?_
        · fun_prop
        · fun_prop
        · show Real.sqrt (1 - Real.cos σ₁ ^ 2) ≠ 0
          rw [hρ₁]
          exact hsin.ne'
      · exact (continuous_const.mul (Real.continuous_arccos.comp continuous_fst)).continuousAt
    have hinv0 : (!₂[Real.arccos (ε * (ε * Real.sin σ₁ * Real.cos θ₁) /
          Real.sqrt (1 - Real.cos σ₁ ^ 2)), ε * Real.arccos (Real.cos σ₁), 0, 0] :
          EuclideanSpace ℝ (Fin 4)) = !₂[θ₁, ε * σ₁, 0, 0] := by
      rw [hρ₁, Real.arccos_cos hσ0.le hσπ.le]
      have : ε * (ε * Real.sin σ₁ * Real.cos θ₁) / Real.sin σ₁ = Real.cos θ₁ := by
        rw [div_eq_iff hsin.ne']
        linear_combination (Real.sin σ₁ * Real.cos θ₁) * hε2
      rw [this, Real.arccos_cos hθ0 hθπ.le]
    have hU : (fun q : ℝ × ℝ × ℝ =>
        (!₂[Real.arccos (ε * q.2.1 / Real.sqrt (1 - q.1 ^ 2)), ε * Real.arccos q.1, 0, 0] :
          EuclideanSpace ℝ (Fin 4))) ⁻¹' N ∩ {q : ℝ × ℝ × ℝ | q.1 ^ 2 < 1}
        ∈ 𝓝 (Real.cos σ₁, ε * Real.sin σ₁ * Real.cos θ₁, Real.sin σ₁ * Real.sin θ₁) := by
      refine Filter.inter_mem (hinvc.preimage_mem_nhds ?_) ?_
      · show N ∈ 𝓝 (!₂[Real.arccos (ε * (ε * Real.sin σ₁ * Real.cos θ₁) /
          Real.sqrt (1 - Real.cos σ₁ ^ 2)), ε * Real.arccos (Real.cos σ₁), 0, 0] :
          EuclideanSpace ℝ (Fin 4))
        rw [hinv0]
        exact hN
      · refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
        show Real.cos σ₁ ^ 2 < 1
        nlinarith [Real.sin_sq_add_cos_sq σ₁]
    have hsum : Real.cos σ₁ ^ 2 + (ε * Real.sin σ₁ * Real.cos θ₁) ^ 2
        + (Real.sin σ₁ * Real.sin θ₁) ^ 2 = 1 := by
      have e1 := Real.sin_sq_add_cos_sq σ₁
      have e0 := Real.sin_sq_add_cos_sq θ₁
      linear_combination (Real.sin σ₁ ^ 2 * Real.cos θ₁ ^ 2) * hε2
        + Real.sin σ₁ ^ 2 * e0 + e1
    obtain ⟨W, hW, hWD⟩ := exists_nhds_spunDisc hr hP hpos hK hsum hU
    refine ⟨W, by rw [hΓ0]; exact hW, fun x hx => ?_⟩
    obtain ⟨a, b, d, ⟨hqN, ha1⟩, h, hd, rfl⟩ := hWD x hx
    refine ⟨_, hqN, rfl, rfl, ?_⟩
    have ha1' : a ^ 2 < 1 := ha1
    have haI := mem_Icc_of_sq_add_sq_add_sq h
    have hρpos : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hρ2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
    have hεb : (ε * b) ^ 2 = b ^ 2 := by linear_combination b ^ 2 * hε2
    have hx1 : (ε * b / Real.sqrt (1 - a ^ 2)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), hεb, hρ2]
      nlinarith [sq_nonneg d]
    have hx := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hx1)
    have hcosθ : Real.cos (Real.arccos (ε * b / Real.sqrt (1 - a ^ 2)))
        = ε * b / Real.sqrt (1 - a ^ 2) := Real.cos_arccos hx.1 hx.2
    have hsinθ : Real.sin (Real.arccos (ε * b / Real.sqrt (1 - a ^ 2)))
        = d / Real.sqrt (1 - a ^ 2) := by
      rw [Real.sin_arccos]
      have : 1 - (ε * b / Real.sqrt (1 - a ^ 2)) ^ 2 = (d / Real.sqrt (1 - a ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, hεb, hρ2]
        have hne : (1 : ℝ) - a ^ 2 ≠ 0 := by linarith
        field_simp
        linarith
      rw [this, Real.sqrt_sq (div_nonneg hd hρpos.le)]
    have hT : ∀ i, spunTube (K 0) m₁ m₂ i
        !₂[Real.arccos (ε * b / Real.sqrt (1 - a ^ 2)), ε * Real.arccos a, 0, 0]
        = K 0 (ε * Real.arccos a) i := by
      intro i
      simp [spunTube]
    have hKa0 : K 0 (ε * Real.arccos a) 0 = P a 0 * (ε * Real.sqrt (1 - a ^ 2)) := by
      rw [hK, hcosε, hsinε, Real.cos_arccos haI.1 haI.2, Real.sin_arccos]
      rfl
    have hKa1 : K 0 (ε * Real.arccos a) 1 = P a 1 := by
      rw [hK, hcosε, Real.cos_arccos haI.1 haI.2]
      rfl
    have hKa2 : K 0 (ε * Real.arccos a) 2 = P a 2 := by
      rw [hK, hcosε, Real.cos_arccos haI.1 haI.2]
      rfl
    ext i
    fin_cases i
    · show spunTube (K 0) m₁ m₂ 0
          !₂[Real.arccos (ε * b / Real.sqrt (1 - a ^ 2)), ε * Real.arccos a, 0, 0]
          * Real.cos (Real.arccos (ε * b / Real.sqrt (1 - a ^ 2))) = P a 0 * b
      rw [hT, hKa0, hcosθ]
      field_simp
      linear_combination (P a 0 * b) * hε2
    · show spunTube (K 0) m₁ m₂ 1
          !₂[Real.arccos (ε * b / Real.sqrt (1 - a ^ 2)), ε * Real.arccos a, 0, 0] = P a 1
      rw [hT, hKa1]
    · show spunTube (K 0) m₁ m₂ 2
          !₂[Real.arccos (ε * b / Real.sqrt (1 - a ^ 2)), ε * Real.arccos a, 0, 0] = P a 2
      rw [hT, hKa2]
    · show ε * (spunTube (K 0) m₁ m₂ 0
          !₂[Real.arccos (ε * b / Real.sqrt (1 - a ^ 2)), ε * Real.arccos a, 0, 0]
          * Real.sin (Real.arccos (ε * b / Real.sqrt (1 - a ^ 2)))) = P a 0 * d
      rw [hT, hKa0, hsinθ]
      field_simp
      linear_combination (P a 0 * d) * hε2

/-- Coordinates of `ℝ⁴` at a point of the spun disc on its plane of symmetry: the parameters
`(y₁, y₀)` of the disc near the pole `(σ, 0, 0)` of the sphere, with `σ = ± 1`, and the two
coordinates `y₂`, `y₃`. -/
noncomputable def spunPoleCoords (σ : ℝ) (P : ℝ → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[P (σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) 0 * y 1,
    P (σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) 1 + y 2,
    P (σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) 2 + y 3,
    P (σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) 0 * y 0]

/-- **Adapted charts of the spun disc on the axis.**  The image of the spun disc in the ball has
an adapted chart at each of the two points where the knot crosses its plane of symmetry. -/
theorem exists_chart_spunDisc_pole (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2])
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      halfSpaceToBall (spunPoint P σ 0 0) ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ halfSpaceToBall '' spunDisc P) =
        φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσI : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> simp
  have hσr : σ ∈ Ioo (-r) r := ⟨by linarith [hσI.1], by linarith [hσI.2]⟩
  have hPσ : 0 < P σ 0 := hpos σ hσI
  -- the domain of the coordinates
  have hV : IsOpen {y : EuclideanSpace ℝ (Fin 4) | y 1 ^ 2 + y 0 ^ 2 < 1} :=
    isOpen_lt (((contDiff_apply_four 1).continuous.pow 2).add
      ((contDiff_apply_four 0).continuous.pow 2)) continuous_const
  have h0V : (0 : EuclideanSpace ℝ (Fin 4)) ∈
      {y : EuclideanSpace ℝ (Fin 4) | y 1 ^ 2 + y 0 ^ 2 < 1} := by
    show (0 : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + (0 : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 < 1
    simp
  have hsq : ∀ y : EuclideanSpace ℝ (Fin 4), y 1 ^ 2 + y 0 ^ 2 < 1 →
      (σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) ^ 2 + y 1 ^ 2 + y 0 ^ 2 = 1 := by
    intro y hy
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linear_combination (1 - y 1 ^ 2 - y 0 ^ 2) * hσ2
  have hαI : ∀ y : EuclideanSpace ℝ (Fin 4), y 1 ^ 2 + y 0 ^ 2 < 1 →
      σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2) ∈ Icc (-1 : ℝ) 1 :=
    fun y hy => mem_Icc_of_sq_add_sq_add_sq (hsq y hy)
  have hα : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) =>
      σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) {y | y 1 ^ 2 + y 0 ^ 2 < 1} := by
    refine contDiffOn_const.mul (ContDiffOn.sqrt ?_ ?_)
    · exact ((contDiff_const.sub ((contDiff_apply_four 1).pow 2)).sub
        ((contDiff_apply_four 0).pow 2)).contDiffOn
    · intro y hy
      have : y 1 ^ 2 + y 0 ^ 2 < 1 := hy
      linarith
  have hg : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) =>
      P (σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2))) {y | y 1 ^ 2 + y 0 ^ 2 < 1} :=
    hP.comp hα fun y hy => ⟨by linarith [(hαI y hy).1], by linarith [(hαI y hy).2]⟩
  have hgi := fun i : Fin 3 => (contDiffOn_euclidean (n := ∞)).1 hg i
  have hΓ : ContDiffOn ℝ ∞ (spunPoleCoords σ P) {y | y 1 ^ 2 + y 0 ^ 2 < 1} := by
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · exact (hgi 0).mul (contDiff_apply_four 1).contDiffOn
    · exact (hgi 1).add (contDiff_apply_four 2).contDiffOn
    · exact (hgi 2).add (contDiff_apply_four 3).contDiffOn
    · exact (hgi 0).mul (contDiff_apply_four 0).contDiffOn
  -- the derivative at the origin
  have hα0 : σ * Real.sqrt (1 - (0 : EuclideanSpace ℝ (Fin 4)) 1 ^ 2
      - (0 : EuclideanSpace ℝ (Fin 4)) 0 ^ 2) = σ := by simp
  have hα' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) =>
      σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 1 ^ 2)
        (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 :=
      ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.pow 2).congr_fderiv
        (by simp)
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 0 ^ 2)
        (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 :=
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.pow 2).congr_fderiv
        (by simp)
    have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => 1 - y 1 ^ 2 - y 0 ^ 2)
        (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 :=
      (((hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 4))).sub h1).sub h0).congr_fderiv
        (by simp)
    exact ((hq.sqrt (by simp)).const_mul σ).congr_fderiv (by simp)
  have hPd : DifferentiableAt ℝ P σ :=
    (hP.contDiffAt (Ioo_mem_nhds hσr.1 hσr.2)).differentiableAt (by simp)
  have hg' : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) =>
      P (σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) i) (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 := by
    intro i
    have hPi : HasDerivAt (fun a => P a i) (deriv P σ i)
        (σ * Real.sqrt (1 - (0 : EuclideanSpace ℝ (Fin 4)) 1 ^ 2
          - (0 : EuclideanSpace ℝ (Fin 4)) 0 ^ 2)) := by
      rw [hα0]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        σ hPd.hasDerivAt
    have := hPi.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 4)) hα'
    exact this.congr_fderiv (by simp)
  obtain ⟨B, hB, hBi⟩ := exists_hasFDerivAt_of_apply (f := spunPoleCoords σ P)
    (L := ![P σ 0 • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ),
      EuclideanSpace.proj 2, EuclideanSpace.proj 3,
      P σ 0 • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)])
    (x := (0 : EuclideanSpace ℝ (Fin 4))) (by
      intro i
      fin_cases i
      · exact ((hg' 0).mul
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
          (by simp)
      · exact ((hg' 1).add
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
          (by simp)
      · exact ((hg' 2).add
          (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
          (by simp)
      · exact ((hg' 0).mul
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
          (by simp))
  have hBinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have e0 := hBi u 0
    have e1 := hBi u 1
    have e2 := hBi u 2
    have e3 := hBi u 3
    rw [hu] at e0 e1 e2 e3
    simp at e0 e1 e2 e3
    ext i
    fin_cases i
    · exact e3.resolve_left hPσ.ne'
    · exact e0.resolve_left hPσ.ne'
    · exact e1.symm
    · exact e2.symm
  have hΓ0 : spunPoleCoords σ P 0 = spunPoint P σ 0 0 := by
    ext i
    fin_cases i <;> simp [spunPoleCoords, spunPoint]
  rw [← hΓ0]
  refine exists_chart_halfSpaceToBall (spunDisc_subset hpos) hV h0V hΓ hB hBinj ?_ ?_ ?_ ?_
  · rw [hΓ0]
    simp [spunPoint]
  · filter_upwards [hV.mem_nhds h0V] with y hy
    have hy' : y 1 ^ 2 + y 0 ^ 2 < 1 := hy
    show 0 ≤ P (σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2)) 0 * y 0 ↔ 0 ≤ y 0
    exact mul_nonneg_iff_of_pos_left (hpos _ (hαI y hy'))
  · filter_upwards [hV.mem_nhds h0V] with y hy h0 h2 h3
    have hy' : y 1 ^ 2 + y 0 ^ 2 < 1 := hy
    refine ⟨σ * Real.sqrt (1 - y 1 ^ 2 - y 0 ^ 2), y 1, y 0, hsq y hy', h0, ?_⟩
    ext i
    fin_cases i <;> simp [spunPoleCoords, spunPoint, h2, h3]
  · intro N hN
    have hinvc : Continuous (fun q : ℝ × ℝ × ℝ =>
        (!₂[q.2.2, q.2.1, 0, 0] : EuclideanSpace ℝ (Fin 4))) :=
      continuous_vec_four (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)
        continuous_const continuous_const
    have hinv0 : (!₂[(0 : ℝ), 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) = 0 := by
      ext i
      fin_cases i <;> rfl
    have hU : (fun q : ℝ × ℝ × ℝ => (!₂[q.2.2, q.2.1, 0, 0] : EuclideanSpace ℝ (Fin 4))) ⁻¹' N
        ∩ {q : ℝ × ℝ × ℝ | 0 < σ * q.1} ∈ 𝓝 (σ, (0 : ℝ), (0 : ℝ)) := by
      refine Filter.inter_mem (hinvc.continuousAt.preimage_mem_nhds ?_) ?_
      · show N ∈ 𝓝 (!₂[(0 : ℝ), 0, 0, 0] : EuclideanSpace ℝ (Fin 4))
        rw [hinv0]
        exact hN
      · refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
        show 0 < σ * σ
        rw [hσ2]
        exact one_pos
    have hsum : σ ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by
      linear_combination hσ2
    obtain ⟨W, hW, hWD⟩ := exists_nhds_spunDisc hr hP hpos hK hsum hU
    refine ⟨W, by rw [hΓ0]; exact hW, fun x hx => ?_⟩
    obtain ⟨a, b, d, ⟨hqN, haσ⟩, h, hd, rfl⟩ := hWD x hx
    refine ⟨_, hqN, rfl, rfl, ?_⟩
    have haσ' : 0 < σ * a := haσ
    have hα : σ * Real.sqrt (1 - b ^ 2 - d ^ 2) = a := by
      rw [show 1 - b ^ 2 - d ^ 2 = a ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      rcases hσ with rfl | rfl
      · rw [abs_of_pos (by linarith)]
        ring
      · rw [abs_of_neg (by linarith)]
        ring
    ext i
    fin_cases i <;> simp [spunPoleCoords, spunPoint, hα]

/-- **A symmetric knot bounds a disc in the ball.**  Let `P` be a smooth curve in `ℝ³`, defined
near `[-1, 1]`, with `P₀ > 0` on `[-1, 1]`, and let `K` be a knot of `ℝ³` with the
parametrization `s ↦ (P₀(cos s) sin s, P₁(cos s), P₂(cos s))`; such a knot is symmetric in the
plane `x₀ = 0`, and it crosses this plane twice.  Then the image in the closed unit ball of the
disc swept by one half of `K` is a slice surface of genus zero of the knot `K` of the
three-sphere. -/
theorem isSliceSurface_spunDisc (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2]) :
    IsSliceSurface K.toSphere (halfSpaceToBall '' spunDisc P) 0 := by
  refine ⟨?_, spunDisc_inter_sphere hpos hK, isOfType_spunDisc hr hP hpos hK⟩
  rintro x ⟨p, ⟨a, b, d, h, hd, rfl⟩, rfl⟩
  have haI := mem_Icc_of_sq_add_sq_add_sq h
  rcases eq_or_lt_of_le haI.2 with ha1 | ha1
  · -- the pole `a = 1`
    have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    have hd0 : d = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    subst ha1 hb hd0
    exact exists_chart_spunDisc_pole hr hP hpos hK (Or.inl rfl)
  rcases eq_or_lt_of_le haI.1 with ha2 | ha2
  · -- the pole `a = -1`
    have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    have hd0 : d = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    subst hb hd0
    rw [← ha2]
    exact exists_chart_spunDisc_pole hr hP hpos hK (Or.inr rfl)
  -- a point off the plane of symmetry
  have hρpos : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hρ2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hσ0 : 0 < Real.arccos a := Real.arccos_pos.2 ha1
  have hσπ : Real.arccos a < Real.pi := Real.arccos_lt_pi.2 ha2
  have hcos : Real.cos (Real.arccos a) = a := Real.cos_arccos haI.1 haI.2
  have hsin : Real.sin (Real.arccos a) = Real.sqrt (1 - a ^ 2) := Real.sin_arccos a
  by_cases hcase : d = 0 ∧ b < 0
  · -- on the knot, on the far side of the plane of symmetry
    obtain ⟨hd0, hb⟩ := hcase
    subst hd0
    have hbρ : b = -Real.sqrt (1 - a ^ 2) := by
      have h1 : b ^ 2 = Real.sqrt (1 - a ^ 2) ^ 2 := by rw [hρ2]; linarith
      nlinarith
    have key := exists_chart_spunDisc_of_sin hr hP hpos hK (σ₁ := Real.arccos a) (θ₁ := 0)
      (Or.inr rfl) hσ0 hσπ le_rfl Real.pi_pos
    rw [hcos, hsin] at key
    have he : spunPoint P a (-1 * Real.sqrt (1 - a ^ 2) * Real.cos 0)
        (Real.sqrt (1 - a ^ 2) * Real.sin 0) = spunPoint P a b 0 := by
      rw [hbρ]
      simp
    rw [he] at key
    exact key
  · have hx1 : (b / Real.sqrt (1 - a ^ 2)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), hρ2]
      nlinarith [sq_nonneg d]
    have hx := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hx1)
    have hθπ : Real.arccos (b / Real.sqrt (1 - a ^ 2)) < Real.pi := by
      rw [Real.arccos_lt_pi, lt_div_iff₀ hρpos]
      by_contra hnot
      rw [not_lt] at hnot
      have hb2 : b ^ 2 ≤ Real.sqrt (1 - a ^ 2) ^ 2 := by rw [hρ2]; nlinarith [sq_nonneg d]
      have hbeq : b = -Real.sqrt (1 - a ^ 2) := by nlinarith
      apply hcase
      refine ⟨?_, by linarith⟩
      have : d ^ 2 = 0 := by
        have h1 : b ^ 2 = Real.sqrt (1 - a ^ 2) ^ 2 := by rw [hbeq]; ring
        rw [hρ2] at h1
        linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have key := exists_chart_spunDisc_of_sin hr hP hpos hK (σ₁ := Real.arccos a)
      (θ₁ := Real.arccos (b / Real.sqrt (1 - a ^ 2))) (Or.inl rfl) hσ0 hσπ
      (Real.arccos_nonneg _) hθπ
    rw [hcos, hsin, Real.cos_arccos hx.1 hx.2, Real.sin_arccos] at key
    have hsd : Real.sqrt (1 - (b / Real.sqrt (1 - a ^ 2)) ^ 2) = d / Real.sqrt (1 - a ^ 2) := by
      have : 1 - (b / Real.sqrt (1 - a ^ 2)) ^ 2 = (d / Real.sqrt (1 - a ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, hρ2]
        have hne : (1 : ℝ) - a ^ 2 ≠ 0 := by nlinarith
        field_simp
        linarith
      rw [this, Real.sqrt_sq (div_nonneg hd hρpos.le)]
    have he : spunPoint P a (1 * Real.sqrt (1 - a ^ 2) * (b / Real.sqrt (1 - a ^ 2)))
        (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - (b / Real.sqrt (1 - a ^ 2)) ^ 2))
        = spunPoint P a b d := by
      rw [hsd]
      congr 1 <;> field_simp
    rw [he] at key
    exact key

end Spun

/-! ### Sums of a knot with its reversed mirror image -/

/-- **The sum of a knot with its reversed mirror image is slice.**  Every connected sum of a
knot of `ℝ³` with its reversed mirror image bounds, in the three-sphere, a slice surface of genus
zero. -/
theorem IsConnectedSum.exists_isSliceSurface_of_mirror_reverse
    {K J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K K.mirror.reverse J) : ∃ S, IsSliceSurface J.toSphere S 0 := by
  obtain ⟨k, P, hk, hP, hpos, hform⟩ := exists_spunProfile_mirror_reverse K
  have hS : IsSliceSurface k.toSphere (halfSpaceToBall '' spunDisc P) 0 :=
    isSliceSurface_spunDisc (r := 2) one_lt_two hP.contDiffOn (fun a _ => hpos a) hform
  exact (Link.isotopic_toSphere_iff.2 (hk.isotopic h)).exists_isSliceSurface hS

/-- Every connected sum of a knot of `ℝ³` with its reversed mirror image has slice genus zero. -/
theorem IsConnectedSum.sliceGenus_eq_zero_of_mirror_reverse
    {K J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K K.mirror.reverse J) : sliceGenus J.toSphere = 0 := by
  obtain ⟨S, hS⟩ := h.exists_isSliceSurface_of_mirror_reverse
  exact Nat.le_zero.1 (Nat.sInf_le ⟨S, hS⟩)

end Knot
