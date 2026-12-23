import Canon.Lemmas.FurtherProofs.TightWeb.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stereographic coordinates on concentric spheres

Off a ray from the origin a point of space has coordinates: its stereographic projection from the
ray, and its norm.

## Main definitions

* `FurtherProofs.TightWeb.spherePoint`
* `FurtherProofs.TightWeb.sphereCoordinates`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- The point of the unit sphere with a given stereographic projection from the first unit
vector. -/
def spherePoint (y : ℂ) : Space := (‖y‖ ^ 2 + 1)⁻¹ • !₂[‖y‖ ^ 2 - 1, 2 * y.re, 2 * y.im]

theorem norm_sq_eq (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem norm_spherePoint (y : ℂ) : ‖spherePoint y‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
  have h : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h' : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [spherePoint, PiLp.smul_apply, smul_eq_mul]
  simp
  field_simp
  rw [h]
  ring

theorem contDiff_spherePoint : ContDiff ℝ ∞ spherePoint := by
  have h : ContDiff ℝ ∞ fun y : ℂ => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  refine ((h.add contDiff_const).inv fun y => by positivity).smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact h.sub contDiff_const
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff

/-- The stereographic projection of a point from the ray of the first unit vector, and its norm. -/
def stereoNorm (x : Space) : ℂ × ℝ := (⟨x 1 / (‖x‖ - x 0), x 2 / (‖x‖ - x 0)⟩, ‖x‖)

theorem norm_smul_spherePoint {r : ℝ} (hr : 0 < r) (y : ℂ) : ‖r • spherePoint y‖ = r := by
  rw [norm_smul, norm_spherePoint, mul_one, Real.norm_of_nonneg hr.le]

theorem norm_sub_smul_spherePoint {r : ℝ} (hr : 0 < r) (y : ℂ) :
    ‖r • spherePoint y‖ - (r • spherePoint y) 0 = 2 * r / (‖y‖ ^ 2 + 1) := by
  have h' : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [norm_smul_spherePoint hr]
  simp [spherePoint]
  field_simp
  ring

theorem stereoNorm_smul_spherePoint {r : ℝ} (hr : 0 < r) (y : ℂ) :
    stereoNorm (r • spherePoint y) = (y, r) := by
  have h' : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  refine Prod.ext (Complex.ext ?_ ?_) (norm_smul_spherePoint hr y) <;>
  · simp only [stereoNorm, norm_sub_smul_spherePoint hr]
    simp [spherePoint]
    field_simp

theorem smul_spherePoint_stereoNorm {x : Space} (hx : x 0 < ‖x‖) :
    (stereoNorm x).2 • spherePoint (stereoNorm x).1 = x := by
  have h₀ : ‖x‖ - x 0 ≠ 0 := (sub_pos.2 hx).ne'
  have hn := norm_sq_eq x
  have hx0 : ‖x‖ ≠ 0 := fun h => by
    rw [h] at hx hn
    nlinarith
  have e : ‖(stereoNorm x).1‖ ^ 2 + 1 = 2 * ‖x‖ / (‖x‖ - x 0) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [stereoNorm]
    field_simp
    linear_combination (-1) * hn
  have e' : ‖(stereoNorm x).1‖ ^ 2 - 1 = 2 * x 0 / (‖x‖ - x 0) := by
    have : ‖(stereoNorm x).1‖ ^ 2 - 1 = 2 * ‖x‖ / (‖x‖ - x 0) - 2 := by rw [← e]; ring
    rw [this]
    field_simp
    ring
  ext i
  simp only [spherePoint, PiLp.smul_apply, smul_eq_mul, e, e']
  fin_cases i <;> simp [stereoNorm] <;> field_simp

theorem ne_zero_of_lt {x : Space} (hx : x 0 < ‖x‖) : x ≠ 0 := fun h => by simp [h] at hx

theorem contDiffOn_stereoNorm : ContDiffOn ℝ ∞ stereoNorm {x | x 0 < ‖x‖} := by
  have hn : ContDiffOn ℝ ∞ (fun x : Space => ‖x‖) {x | x 0 < ‖x‖} :=
    contDiffOn_id.norm ℝ fun x hx => ne_zero_of_lt hx
  have hi (i : Fin 3) : ContDiff ℝ ∞ fun x : Space => x i := contDiff_euclidean.1 contDiff_id i
  have hd (i : Fin 3) : ContDiffOn ℝ ∞ (fun x : Space => x i / (‖x‖ - x 0)) {x | x 0 < ‖x‖} :=
    (hi i).contDiffOn.div (hn.sub (hi 0).contDiffOn) fun x hx => (sub_pos.2 hx).ne'
  exact (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn ((hd 1).prodMk (hd 2))).prodMk hn

/-- Stereographic coordinates on the spheres round the origin. -/
def sphereCoordinates : OpenPartialHomeomorph (ℂ × ℝ) Space where
  toFun p := p.2 • spherePoint p.1
  invFun := stereoNorm
  source := univ ×ˢ Ioi 0
  target := {x | x 0 < ‖x‖}
  map_source' p hp := by
    have hp2 : 0 < p.2 := hp.2
    change (p.2 • spherePoint p.1) 0 < ‖p.2 • spherePoint p.1‖
    rw [← sub_pos, norm_sub_smul_spherePoint hp2 p.1]
    positivity
  map_target' x hx := ⟨trivial, norm_pos_iff.2 (ne_zero_of_lt hx)⟩
  left_inv' p hp := stereoNorm_smul_spherePoint hp.2 p.1
  right_inv' x hx := smul_spherePoint_stereoNorm hx
  open_source := isOpen_univ.prod isOpen_Ioi
  open_target := isOpen_lt (by fun_prop) (by fun_prop)
  continuousOn_toFun := (continuous_snd.smul
    (contDiff_spherePoint.continuous.comp continuous_fst)).continuousOn
  continuousOn_invFun := contDiffOn_stereoNorm.continuousOn

theorem contDiff_sphereCoordinates : ContDiff ℝ ∞ sphereCoordinates :=
  contDiff_snd.smul (contDiff_spherePoint.comp contDiff_fst)

/-- The points without coordinates are on a ray of the tripod. -/
theorem mem_tripod_of_le {x : Space} (hx : ‖x‖ ≤ x 0) : x ∈ tripod := by
  have h0 := (norm_nonneg x).trans hx
  have h : x 1 ^ 2 + x 2 ^ 2 ≤ 0 := by
    have := pow_le_pow_left₀ (norm_nonneg x) hx 2
    rw [norm_sq_eq] at this
    linarith
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  exact ⟨h2, 0, x 0, h0, by simp, by simp [h1]⟩

end FurtherProofs.TightWeb
