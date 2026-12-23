/-
Two functions to the circle that make the angle of the closed manifold of a knot of degree one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosureField

/-!
# Dual functions for the angle of the closed manifold

On the torus part of the closed manifold of a knot the second coordinate, collapsed to `1` away
from `-1`, extends by `1` over the exterior of the knot.  Together with the function dual to the
surface and the angle it maps the closed manifold to the three-torus with one point over every
`(-1, 1, c)`.

## Main definitions and results

* `FurtherProofs.PropertyP.waistDual`: the function of the second coordinate.
* `FurtherProofs.PropertyP.dual_eq_iff`: the one point over a value.
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Sutured GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

/-- A number between `1` and `z` that is `1` on the right half plane and `z` far to the left. -/
def waistVector (z : ℂ) : ℂ := 1 + Real.smoothTransition (-2 * z.re) • (z - 1)

/-- The map of the circle that is `1` on the right half and `z` far to the left. -/
def waist (z : ℂ) : ℂ := ‖waistVector z‖⁻¹ • waistVector z

/-- On the right half plane the map is `1`. -/
theorem waist_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) : waist z = 1 := by
  have h : waistVector z = 1 := by
    rw [waistVector, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
  simp [waist, h]

/-- Far to the left the map is the identity. -/
theorem waist_of_re_le {z : Circle} (hz : (z : ℂ).re ≤ -1 / 2) : waist z = z := by
  have h : waistVector z = z := by
    rw [waistVector, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
      add_sub_cancel]
  simp [waist, h, Circle.norm_coe]

/-- On the left half of the circle the number is real at `-1` only. -/
theorem eq_neg_one_of_im_waistVector {z : Circle} (hz : (z : ℂ).re < 0)
    (h : (waistVector z).im = 0) : (z : ℂ) = -1 := by
  have h1 : Real.smoothTransition (-2 * (z : ℂ).re) * (z : ℂ).im = 0 := by
    simpa [waistVector] using h
  have him := (mul_eq_zero.1 h1).resolve_left (Real.smoothTransition.pos_of_pos (by linarith)).ne'
  refine Complex.ext ?_ (by simpa using him)
  rcases mul_self_eq_one_iff.1 (show (z : ℂ).re * (z : ℂ).re = 1 by
    linarith [circle_re_sq_add z, show (z : ℂ).im ^ 2 = 0 by rw [him]; ring]) with h | h
  · linarith
  · simpa using h

/-- On the circle the number does not vanish. -/
theorem waistVector_ne_zero (z : Circle) : waistVector z ≠ 0 := by
  intro h
  rcases le_or_gt 0 (z : ℂ).re with hz | hz
  · rw [waistVector, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero] at h
    exact one_ne_zero h
  · have h1 := eq_neg_one_of_im_waistVector hz (by rw [h]; rfl)
    rw [waistVector, h1, Real.smoothTransition.one_of_one_le (by norm_num)] at h
    norm_num at h

/-- The map is smooth on the circle. -/
theorem contDiffAt_waist (z : Circle) : ContDiffAt ℝ ∞ waist z := by
  have h : ContDiff ℝ ∞ waistVector :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul Complex.reCLM.contDiff)).smul (contDiff_id.sub contDiff_const))
  exact ((h.contDiffAt.norm ℝ (waistVector_ne_zero z)).inv
    (norm_ne_zero_iff.2 (waistVector_ne_zero z))).smul h.contDiffAt

/-- The values of the map have norm one. -/
theorem norm_waist (z : Circle) : ‖waist z‖ = 1 := by
  rw [waist, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (waistVector_ne_zero z))]

/-- The map takes the value `-1` at `-1` only. -/
theorem waist_eq_neg_one_iff (z : Circle) : waist z = -1 ↔ z = Circle.exp Real.pi := by
  rw [show z = Circle.exp Real.pi ↔ (z : ℂ) = -1 by
    rw [← Circle.coe_inj, Circle.coe_exp, Complex.exp_pi_mul_I]]
  constructor
  · intro h
    have hre : (z : ℂ).re < 0 := not_le.1 fun h0 => by
      rw [waist_of_re_nonneg h0] at h
      norm_num at h
    refine eq_neg_one_of_im_waistVector hre ?_
    simpa [waist, waistVector_ne_zero] using congrArg Complex.im h
  · intro h
    rw [waist_of_re_le (by rw [h]; norm_num), h]

variable {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The second coordinate of the torus part, collapsed to `1` away from `-1`. -/
def waistDual : Closed T → ℂ := glueFun T (fun _ => 1) fun y => waist (torusCoord 1 y.1)

/-- The function on the torus part. -/
theorem waistDual_inr (y : piece) : waistDual T ((gluing T).inr y) = waist (torusCoord 1 y.1) :=
  glueFun_inr T (g := fun y => waist (torusCoord 1 y.1))
    (fun _ hx => waist_of_re_nonneg (toPiece_mem T hx).1.le) y

/-- The function is smooth. -/
theorem contMDiff_waistDual : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (waistDual T) :=
  contMDiff_glueFun T contMDiff_const
    (fun y => ContMDiffAt.comp (g := waist) y (contDiffAt_waist _).contMDiffAt
      ((contMDiff_coe_sphere.comp (contMDiff_torusCoord 1)).comp contMDiff_subtype_val y))
    fun _ hx => waist_of_re_nonneg (toPiece_mem T hx).1.le

/-- The function has norm one. -/
theorem norm_waistDual (p : Closed T) : ‖waistDual T p‖ = 1 := by
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · exact norm_one
  · exact (congrArg norm (waistDual_inr T y)).trans (norm_waist _)

/-- The point of the torus part over `(-1, 1, c)`. -/
def dualPoint (c : Circle) : piece :=
  ⟨torusPoint c (Circle.exp Real.pi) (Circle.exp Real.pi), mem_piece_of_re_nonpos (by
    rw [torusCoord_one, Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num)⟩

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- One point lies over `(-1, 1, c)`. -/
theorem dual_eq_iff (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (c : Circle) (p : Closed T) :
    (waistDual T p = -1 ∧ surfaceDual T p = 1 ∧ closedAngle T φ p = c) ↔
      p = (gluing T).inr (dualPoint c) := by
  have hy : ∀ y : piece, (waistDual T ((gluing T).inr y) = -1 ∧
      surfaceDual T ((gluing T).inr y) = 1 ∧ closedAngle T φ ((gluing T).inr y) = c) ↔
      y = dualPoint c := fun y => by
    rw [waistDual_inr, waist_eq_neg_one_iff, surfaceDual_inr_eq_one_iff, closedAngle_inr T hX hT,
      Circle.coe_inj]
    constructor
    · rintro ⟨h1, h2, h0⟩
      exact Subtype.ext (by rw [← torusPoint_torusCoord y.1, h0, h1, h2]; rfl)
    · rintro rfl
      simp [dualPoint]
  constructor
  · intro h
    obtain ⟨y, -, rfl⟩ := (surfaceDual_eq_one_iff T p).1 h.2.1
    rw [(hy y).1 h]
  · rintro rfl
    exact (hy _).2 rfl

end FurtherProofs.PropertyP

end
