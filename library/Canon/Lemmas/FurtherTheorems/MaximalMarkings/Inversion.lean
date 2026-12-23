/-
The inversion of the plane about a real point, on round discs about other real points.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowMap
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Inversion about a real point

The map `w ↦ q - 1 / w` keeps the two sides of the real axis and carries circles about real points
to such circles.  It turns a disc about `q` inside out.

## Main definitions

* `FurtherTheorems.MaximalMarkings.inversion q`: the map.
* `FurtherTheorems.MaximalMarkings.invertedCircle q`: the circle which goes to a given one.

## Main results

* `FurtherTheorems.MaximalMarkings.dist_inversion_of_pos`: discs away from `q`.
* `FurtherTheorems.MaximalMarkings.dist_inversion_of_neg`: discs which contain `q`.
-/

open Metric Set BordismPresentation
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The map `w ↦ q - 1 / w`. -/
def inversion (q : ℝ) (w : ℂ) : ℂ :=
  q - w⁻¹

/-- The power of the point `q` with respect to the circle with this centre and radius. -/
def power (q : ℝ) (C : ℝ × ℝ) : ℝ :=
  (q - C.1) ^ 2 - C.2 ^ 2

/-- The centre and the radius of the circle which `w ↦ q - 1 / w` carries to a given one. -/
def invertedCircle (q : ℝ) (C : ℝ × ℝ) : ℝ × ℝ :=
  ((q - C.1) / power q C, C.2 / |power q C|)

variable {q : ℝ} {C : ℝ × ℝ} {w : ℂ}

/-- Different points have different images. -/
theorem inversion_injective (q : ℝ) : Function.Injective (inversion q) := fun _ _ h =>
  inv_injective (sub_right_injective h)

/-- Every point is an image. -/
theorem inversion_inv_sub (q : ℝ) (z : ℂ) : inversion q (q - z)⁻¹ = z := by
  rw [inversion, inv_inv, sub_sub_cancel]

/-- The disc about `q` is turned inside out. -/
theorem dist_inversion (q : ℝ) (w : ℂ) : dist (inversion q w) q = ‖w‖⁻¹ := by
  rw [inversion, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_inv]

/-- The two sides of the real axis are kept. -/
theorem sign_im_inversion (q : ℝ) (w : ℂ) :
    SignType.sign (inversion q w).im = SignType.sign w.im := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [inversion]
  · have h : (inversion q w).im = (Complex.normSq w)⁻¹ * w.im := by
      simp [inversion, Complex.inv_im, div_eq_inv_mul]
    rw [h, sign_mul, sign_pos (inv_pos.2 (Complex.normSq_pos.2 hw)), one_mul]

/-- The inversion preserves the orientation. -/
theorem isOrientationPreservingAt_inversion (q : ℝ) (hw : w ≠ 0) :
    IsOrientationPreservingAt (inversion q) w := by
  refine Complex.isOrientationPreservingAt_of_hasDerivAt ((hasDerivAt_inv hw).const_sub _)
    (neg_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hw)))) ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  exact continuousAt_const.sub (continuousAt_inv₀ hv)

/-- A comparison of squares of distances. -/
theorem sq_dist_inversion (hw : w ≠ 0) (hC : power q C ≠ 0) :
    (dist (inversion q w) C.1 ^ 2 - C.2 ^ 2) * ‖w‖ ^ 2 =
      power q C * (dist w (invertedCircle q C).1 ^ 2 - (invertedCircle q C).2 ^ 2) := by
  have key : ∀ (z : ℂ) (y : ℝ), dist z y ^ 2 = ‖z‖ ^ 2 - 2 * y * z.re + y ^ 2 := fun z y => by
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have h₁ : dist (inversion q w) C.1 * ‖w‖ = ‖(q - C.1 : ℝ) * w - 1‖ := by
    rw [dist_eq_norm, ← norm_mul, inversion]
    congr 1
    push_cast
    field_simp
    ring
  have h₂ : (dist (inversion q w) C.1 * ‖w‖) ^ 2 =
      (q - C.1) ^ 2 * ‖w‖ ^ 2 - 2 * (q - C.1) * w.re + 1 := by
    rw [h₁, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have h₃ : power q C * ((q - C.1) / power q C) = q - C.1 := mul_div_cancel₀ _ hC
  have h₄ : power q C * ((q - C.1) / power q C) ^ 2 - power q C * (C.2 / |power q C|) ^ 2 = 1 := by
    rw [div_pow, div_pow, sq_abs]
    field_simp
    rw [power]
  rw [sub_mul, ← mul_pow, h₂, key]
  simp only [invertedCircle]
  have h₅ : power q C = (q - C.1) ^ 2 - C.2 ^ 2 := rfl
  linear_combination 2 * w.re * h₃ - h₄ - ‖w‖ ^ 2 * h₅

/-- Signs of two factors which agree up to positive numbers. -/
private theorem sign_factor {x y n c : ℝ} (hn : 0 < n) (hc : 0 < c) (h : x * n = c * y) :
    (x ≤ 0 ↔ y ≤ 0) ∧ (x < 0 ↔ y < 0) := by
  have key : ∀ {x y : ℝ}, x * n = c * y → (x ≤ 0 ↔ y ≤ 0) := fun h => by
    rw [← not_lt, ← not_lt, ← mul_pos_iff_of_pos_right hn, h, mul_pos_iff_of_pos_left hc]
  refine ⟨key h, ?_⟩
  rw [← not_le, ← not_le, ← neg_nonpos, ← neg_nonpos (a := y),
    key (show -x * n = c * -y by linarith)]

/-- **Discs which do not contain `q`** come from discs. -/
theorem dist_inversion_of_pos (hw : w ≠ 0) (hC : 0 < power q C) (hr : 0 < C.2) :
    (dist (inversion q w) C.1 ≤ C.2 ↔
        dist w (invertedCircle q C).1 ≤ (invertedCircle q C).2) ∧
      (dist (inversion q w) C.1 < C.2 ↔
        dist w (invertedCircle q C).1 < (invertedCircle q C).2) := by
  have hr' : 0 < (invertedCircle q C).2 := div_pos hr (abs_pos.2 hC.ne')
  have h := sign_factor (by positivity) hC (sq_dist_inversion hw hC.ne')
  rwa [sub_nonpos, sub_nonpos, sub_neg, sub_neg, sq_le_sq₀ dist_nonneg hr.le,
    sq_lt_sq₀ dist_nonneg hr.le, sq_le_sq₀ dist_nonneg hr'.le, sq_lt_sq₀ dist_nonneg hr'.le] at h

/-- **Discs which contain `q`** come from the outsides of discs. -/
theorem dist_inversion_of_neg (hw : w ≠ 0) (hC : power q C < 0) (hr : 0 < C.2) :
    (dist (inversion q w) C.1 ≤ C.2 ↔
        (invertedCircle q C).2 ≤ dist w (invertedCircle q C).1) ∧
      (dist (inversion q w) C.1 < C.2 ↔
        (invertedCircle q C).2 < dist w (invertedCircle q C).1) := by
  have hr' : 0 < (invertedCircle q C).2 := div_pos hr (abs_pos.2 hC.ne)
  have h := sign_factor (by positivity) (neg_pos.2 hC) <| (sq_dist_inversion hw hC.ne).trans
    (neg_mul_neg _ _).symm
  rwa [neg_sub, sub_nonpos, sub_nonpos, sub_neg, sub_neg, sq_le_sq₀ dist_nonneg hr.le,
    sq_lt_sq₀ dist_nonneg hr.le, sq_le_sq₀ hr'.le dist_nonneg, sq_lt_sq₀ hr'.le dist_nonneg] at h

/-- The point which goes to infinity lies inside or outside. -/
theorem dist_zero_invertedCircle (hC : power q C ≠ 0) (hr : 0 < C.2) :
    (0 < power q C → (invertedCircle q C).2 < dist (0 : ℂ) (invertedCircle q C).1) ∧
      (power q C < 0 → dist (0 : ℂ) (invertedCircle q C).1 < (invertedCircle q C).2) := by
  have hP := abs_pos.2 hC
  have e : dist (0 : ℂ) (invertedCircle q C).1 = |q - C.1| / |power q C| := by
    rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, invertedCircle, abs_div]
  rw [e, invertedCircle, div_lt_div_iff_of_pos_right hP, div_lt_div_iff_of_pos_right hP, power,
    sub_pos, sub_neg, sq_lt_sq, sq_lt_sq, abs_of_pos hr]
  exact ⟨id, id⟩

/-- **Circles** come from circles. -/
theorem image_inversion_sphere (hC : power q C ≠ 0) (hr : 0 < C.2) :
    inversion q '' sphere ((invertedCircle q C).1 : ℂ) (invertedCircle q C).2 =
      sphere (C.1 : ℂ) C.2 := by
  have h₀ := dist_zero_invertedCircle hC hr
  have key : ∀ w : ℂ, w ≠ 0 → (inversion q w ∈ sphere (C.1 : ℂ) C.2 ↔
      w ∈ sphere ((invertedCircle q C).1 : ℂ) (invertedCircle q C).2) := fun w hw => by
    rw [mem_sphere, mem_sphere]
    rcases lt_or_gt_of_ne hC with h | h
    · have := dist_inversion_of_neg hw h hr
      rw [eq_iff_le_not_lt, this.1, this.2, eq_comm, eq_iff_le_not_lt]
    · have := dist_inversion_of_pos hw h hr
      rw [eq_iff_le_not_lt, this.1, this.2, ← eq_iff_le_not_lt]
  ext z
  refine ⟨?_, fun hz => ⟨(q - z)⁻¹, (key _ ?_).1 ?_, inversion_inv_sub q z⟩⟩
  · rintro ⟨w, hw, rfl⟩
    refine (key w ?_).2 hw
    rintro rfl
    rcases lt_or_gt_of_ne hC with h | h
    exacts [(h₀.2 h).ne (mem_sphere.1 hw), (h₀.1 h).ne' (mem_sphere.1 hw)]
  · refine inv_ne_zero (sub_ne_zero.2 ?_)
    rintro rfl
    rw [mem_sphere, dist_ofReal] at hz
    exact hC (by rw [power, ← hz, sq_abs, sub_self])
  · rwa [inversion_inv_sub]

/-- The circle about `q` comes from one about `0`. -/
theorem image_inversion_sphere_zero (q r : ℝ) :
    inversion q '' sphere 0 r⁻¹ = sphere (q : ℂ) r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere, dist_inversion, mem_sphere_zero_iff_norm.1 hw, inv_inv]
  · refine fun hz => ⟨(q - z)⁻¹, ?_, inversion_inv_sub q z⟩
    rw [mem_sphere_zero_iff_norm, norm_inv, ← dist_eq_norm, dist_comm, mem_sphere.1 hz]

end FurtherTheorems.MaximalMarkings
