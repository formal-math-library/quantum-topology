/-
The complex coordinate of the unit sphere as the projective line.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The complex coordinate of the projective line

A unit vector `n` of `ℝ³` stands for the line of `ℂ²` that `lineProjection n` fixes.  Off the south
pole this line is spanned by `(1, t)` for the stereographic coordinate `t` of `n`.

## Main results

* `FurtherProofs.OoguriVafa.linePoint`, `FurtherProofs.OoguriVafa.lineCoord`: the unit vector of
  the line of `(1, z)`, and the coordinate; they are inverse to each other.
* `FurtherProofs.OoguriVafa.lineProjection_mulVec_eq_iff`: the line in the coordinate.
* `FurtherProofs.OoguriVafa.fderiv_lineCoord_cross`: the coordinate is holomorphic.
-/

open ConifoldTransition
open scoped ContDiff Matrix

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The unit vector whose line is spanned by `(1, z)`. -/
def linePoint (z : ℂ) : Fin 3 → ℝ :=
  (1 + Complex.normSq z)⁻¹ • ![2 * z.re, 2 * z.im, 1 - Complex.normSq z]

/-- The coordinate `t` of the line of `n`, which is spanned by `(1, t)`. -/
def lineCoord (n : Fin 3 → ℝ) : ℂ := ⟨n 0 / (1 + n 2), n 1 / (1 + n 2)⟩

/-- The third coordinate of the unit vector of a line is not `-1`. -/
theorem one_add_linePoint (z : ℂ) : 1 + linePoint z 2 = 2 * (1 + Complex.normSq z)⁻¹ := by
  have h : 1 + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  simp only [linePoint, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  field_simp
  ring

/-- The unit vector of a line has length one. -/
theorem linePoint_dotProduct_self (z : ℂ) : linePoint z ⬝ᵥ linePoint z = 1 := by
  have h : 1 + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  simp only [linePoint, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  field_simp
  rw [Complex.normSq_apply]
  ring

/-- The coordinate of the line of `(1, z)` is `z`. -/
theorem lineCoord_linePoint (z : ℂ) : lineCoord (linePoint z) = z := by
  have h : 1 + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  apply Complex.ext <;> simp only [lineCoord, one_add_linePoint] <;> simp [linePoint] <;> field_simp

/-- The unit vector with a given coordinate. -/
theorem linePoint_lineCoord {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (h : n 2 ≠ -1) :
    linePoint (lineCoord n) = n := by
  have h0 : 1 + n 2 ≠ 0 := fun h0 => h (by linarith)
  have hn' : n 0 ^ 2 + n 1 ^ 2 = (1 - n 2) * (1 + n 2) := by
    simp only [dotProduct, Fin.sum_univ_three] at hn
    linarith
  have h1 : Complex.normSq (lineCoord n) = (1 - n 2) / (1 + n 2) := by
    rw [Complex.normSq_apply, lineCoord]
    field_simp
    linarith
  funext i
  simp only [linePoint, h1, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [lineCoord] <;> field_simp <;> ring

/-- The coordinate is smooth off the south pole. -/
theorem contDiffAt_lineCoord {n : Fin 3 → ℝ} (h : n 2 ≠ -1) : ContDiffAt ℝ ∞ lineCoord n := by
  have h0 : 1 + n 2 ≠ 0 := fun h0 => h (by linarith)
  have h1 : ∀ i, ContDiffAt ℝ ∞ (fun n : Fin 3 → ℝ => n i / (1 + n 2)) n := fun i =>
    (contDiff_apply ℝ ℝ i).contDiffAt.div
      (contDiff_const.add (contDiff_apply ℝ ℝ 2)).contDiffAt h0
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp n ((h1 0).prodMk (h1 1))

/-- The unit vector of a line depends smoothly on the coordinate. -/
theorem contDiff_linePoint : ContDiff ℝ ∞ linePoint := by
  have h1 : ContDiff ℝ ∞ Complex.normSq := by
    simp only [funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine ((contDiff_const.add h1).inv fun z => ?_).smul (contDiff_pi.2 fun i => ?_)
  · linarith [Complex.normSq_nonneg z]
  · fin_cases i
    exacts [contDiff_const.mul Complex.reCLM.contDiff, contDiff_const.mul Complex.imCLM.contDiff,
      contDiff_const.sub h1]

/-- The line of `n` consists of the multiples of `(1, t)`. -/
theorem lineProjection_mulVec_eq_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (h : n 2 ≠ -1)
    (v : Fin 2 → ℂ) : lineProjection n *ᵥ v = v ↔ v 1 = lineCoord n * v 0 := by
  have h0 : (1 + n 2 : ℂ) ≠ 0 := fun h0 => h (by
    have := congrArg Complex.re h0
    simp at this
    linarith)
  have hn' : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 = (1 - n 2) * (1 + n 2) := by
    simp only [dotProduct, Fin.sum_univ_three] at hn
    have := congrArg (fun r : ℝ => (r : ℂ)) hn
    push_cast at this
    linear_combination this
  have h1 : lineCoord n * (1 + n 2) = n 0 + n 1 * Complex.I := by
    have h2 : 1 + n 2 ≠ 0 := fun h0 => h (by linarith)
    apply Complex.ext <;> simp [lineCoord, div_mul_cancel₀ _ h2]
  rw [funext_iff, Fin.forall_fin_two]
  simp only [lineProjection, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨h2, h3⟩
    refine mul_right_cancel₀ h0 ?_
    linear_combination -2 * h3 - v 0 * h1
  · intro h2
    have h3 : ((n 0 : ℂ) - n 1 * Complex.I) * lineCoord n = 1 - n 2 := by
      refine mul_right_cancel₀ h0 ?_
      linear_combination ((n 0 : ℂ) - n 1 * Complex.I) * h1 + hn' - (n 1 : ℂ) ^ 2 * Complex.I_sq
    rw [h2]
    constructor
    · linear_combination v 0 * h3 / 2
    · linear_combination -v 0 * h1 / 2

/-- The derivative of the coordinate. -/
theorem fderiv_lineCoord {n : Fin 3 → ℝ} (h : n 2 ≠ -1) (a : Fin 3 → ℝ) :
    fderiv ℝ lineCoord n a = ⟨(a 0 * (1 + n 2) - n 0 * a 2) / (1 + n 2) ^ 2,
      (a 1 * (1 + n 2) - n 1 * a 2) / (1 + n 2) ^ 2⟩ := by
  have h0 : 1 + n 2 ≠ 0 := fun h0 => h (by linarith)
  have h1 := ((contDiffAt_lineCoord h).differentiableAt (by simp)).hasFDerivAt
  have hi := fun i : Fin 3 => (hasFDerivAt_apply (𝕜 := ℝ) i n).mul
    ((hasDerivAt_inv h0).comp_hasFDerivAt n ((hasFDerivAt_apply (𝕜 := ℝ) 2 n).const_add 1))
  apply Complex.ext
  · exact (DFunLike.congr_fun ((Complex.reCLM.hasFDerivAt.comp n h1).unique (hi 0)) a).trans
      (by simp; field_simp; ring)
  · exact (DFunLike.congr_fun ((Complex.imCLM.hasFDerivAt.comp n h1).unique (hi 1)) a).trans
      (by simp; field_simp; ring)

/-- **The coordinate is holomorphic**: a quarter turn of the sphere about `n` multiplies its
derivative by `i`. -/
theorem fderiv_lineCoord_cross {n a : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (h : n 2 ≠ -1)
    (ha : n ⬝ᵥ a = 0) :
    fderiv ℝ lineCoord n (n ⨯₃ a) = Complex.I * fderiv ℝ lineCoord n a := by
  have h0 : 1 + n 2 ≠ 0 := fun h0 => h (by linarith)
  simp only [dotProduct, Fin.sum_univ_three] at hn ha
  rw [fderiv_lineCoord h, fderiv_lineCoord h]
  apply Complex.ext <;> simp [cross_apply] <;> field_simp
  · linear_combination n 1 * ha - a 1 * hn
  · linear_combination a 0 * hn - n 0 * ha

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
