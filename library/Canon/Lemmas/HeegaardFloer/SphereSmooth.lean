/-
The embedding of the Riemann sphere onto the equatorial sphere of the 3-sphere is smooth with
injective derivative.
-/
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.HeegaardFloer.SphereEmbedding
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The Riemann sphere is smoothly embedded in the 3-sphere

The inverse of the stereographic projection embeds the Riemann sphere `ℂ ∪ {∞}` onto the
equatorial 2-sphere `x₁ = 0` of the unit sphere of `ℝ⁴`: the embedding
`HeegaardFloer.SphereDiagram.embed`.  In both coordinates `z` and `1 / z` of the Riemann sphere
it is a stereographic parametrisation, which is smooth and has the stereographic projection as a
left inverse.

## Main results

* `HeegaardFloer.SphereDiagram.coe_embed_sphereInv`: the embedding in the coordinate `1 / z`.
* `HeegaardFloer.SphereDiagram.contMDiff_and_injective_mfderiv_embed`: the embedding is smooth,
  and its derivative is injective at every point.
-/

noncomputable section

namespace HeegaardFloer

namespace SphereDiagram

open Set Metric Topology Filter Manifold3 Manifold3.UnknotDiagram
open Canon.Models.RiemannSphereOnePoint

open scoped Manifold ContDiff

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold

/-- The image of the point with the inverse coordinate `w`, which is `∞` when `w = 0`. -/
theorem coe_embed_sphereInv (w : ℂ) :
    ((embed (sphereInv (w : OnePoint ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
    !₂[-1 * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1), 0,
      2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1), -1 * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)] := by
  by_cases hw : w = 0
  · subst hw
    rw [sphereInv_zero, embed_infty, coe_zPt]
    simp
  · rw [sphereInv_coe_of_ne hw, coe_embed_coe, planeVec_eq]
    have hn : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
      intro h0
      apply hw
      have h1 : w.re = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
      have h2 : w.im = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
      exact Complex.ext h1 h2
    have hp : (0 : ℝ) < w.re ^ 2 + w.im ^ 2 + 1 := by positivity
    rw [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ← sq, ← sq]
    ext i
    fin_cases i
    · change 1 * ((w.re / (w.re ^ 2 + w.im ^ 2)) ^ 2 + (-w.im / (w.re ^ 2 + w.im ^ 2)) ^ 2 - 1) /
        ((w.re / (w.re ^ 2 + w.im ^ 2)) ^ 2 + (-w.im / (w.re ^ 2 + w.im ^ 2)) ^ 2 + 1) =
        -1 * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1)
      field_simp
      ring
    · rfl
    · change 2 * (w.re / (w.re ^ 2 + w.im ^ 2)) /
        ((w.re / (w.re ^ 2 + w.im ^ 2)) ^ 2 + (-w.im / (w.re ^ 2 + w.im ^ 2)) ^ 2 + 1) =
        2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1)
      field_simp
      ring
    · change 1 * (2 * (-w.im / (w.re ^ 2 + w.im ^ 2))) /
        ((w.re / (w.re ^ 2 + w.im ^ 2)) ^ 2 + (-w.im / (w.re ^ 2 + w.im ^ 2)) ^ 2 + 1) =
        -1 * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)
      field_simp
      ring

/-- The stereographic parametrisation of the equatorial sphere, with the sign `σ`, is smooth. -/
theorem contDiff_stereographic (σ : ℝ) :
    ContDiff ℝ ∞ fun w : ℂ =>
      (!₂[σ * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1), 0,
        2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1), σ * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)] :
        EuclideanSpace ℝ (Fin 4)) := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have hN : ContDiff ℝ ∞ fun w : ℂ => w.re ^ 2 + w.im ^ 2 + 1 :=
    ((hre.pow 2).add (him.pow 2)).add contDiff_const
  have h0 : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 + 1 ≠ 0 := fun w => by positivity
  exact SmoothEmbedding.contDiff_vec4
    ((contDiff_const.mul (((hre.pow 2).add (him.pow 2)).sub contDiff_const)).div hN h0)
    contDiff_const ((contDiff_const.mul hre).div hN h0)
    ((contDiff_const.mul (contDiff_const.mul him)).div hN h0)

/-- The stereographic projection of `ℝ⁴` with the sign `σ`: the point `x` goes to
`(x₂ + σ i x₃) / (1 - σ x₀)`. -/
def stereoProj (σ : ℝ) (e : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (((e 2 : ℝ) : ℂ) + ((σ * e 3 : ℝ) : ℂ) * Complex.I) / ((1 - σ * e 0 : ℝ) : ℂ)

/-- The stereographic projection with the sign `σ = ±1` is a left inverse of the stereographic
parametrisation with the same sign. -/
theorem stereoProj_stereographic {σ : ℝ} (hσ : σ ^ 2 = 1) (w : ℂ) :
    stereoProj σ !₂[σ * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1), 0,
      2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1), σ * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)] = w := by
  have hp : (0 : ℝ) < w.re ^ 2 + w.im ^ 2 + 1 := by positivity
  have hd : 1 - σ * (σ * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1)) =
      2 / (w.re ^ 2 + w.im ^ 2 + 1) := by
    field_simp
    linear_combination (1 - (w.re ^ 2 + w.im ^ 2)) * hσ
  have hi : σ * (σ * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)) =
      2 / (w.re ^ 2 + w.im ^ 2 + 1) * w.im := by
    field_simp
    linear_combination w.im * hσ
  have hr : 2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1) = 2 / (w.re ^ 2 + w.im ^ 2 + 1) * w.re := by
    ring
  have h2 : ((2 / (w.re ^ 2 + w.im ^ 2 + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_pos two_pos hp).ne'
  simp only [stereoProj, Matrix.cons_val_zero, Matrix.cons_val]
  rw [hd, hi, hr, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← mul_add,
    mul_div_cancel_left₀ _ h2, Complex.re_add_im]

/-- The stereographic projection with the sign `σ` is differentiable off the points with
`σ x₀ = 1`. -/
theorem differentiableAt_stereoProj {σ : ℝ} {e : EuclideanSpace ℝ (Fin 4)}
    (h : 1 - σ * e 0 ≠ 0) : DifferentiableAt ℝ (stereoProj σ) e := by
  have hc := SmoothEmbedding.differentiable_coord
  have hd : Differentiable ℝ fun e : EuclideanSpace ℝ (Fin 4) => ((1 - σ * e 0 : ℝ) : ℂ) :=
    Complex.ofRealCLM.differentiable.comp
      ((differentiable_const (1 : ℝ)).sub ((hc 0).const_mul σ))
  have hn : Differentiable ℝ fun e : EuclideanSpace ℝ (Fin 4) =>
      ((e 2 : ℝ) : ℂ) + ((σ * e 3 : ℝ) : ℂ) * Complex.I :=
    SmoothEmbedding.differentiable_ofReal_add_ofReal_mul_I (hc 2) ((hc 3).const_mul σ)
  have key : DifferentiableAt ℝ (fun e : EuclideanSpace ℝ (Fin 4) =>
      (((e 2 : ℝ) : ℂ) + ((σ * e 3 : ℝ) : ℂ) * Complex.I) * ((1 - σ * e 0 : ℝ) : ℂ)⁻¹) e :=
    hn.differentiableAt.mul (hd.differentiableAt.inv (Complex.ofReal_ne_zero.2 h))
  exact key

/-- The embedding of the Riemann sphere onto the equatorial sphere of the 3-sphere is smooth,
and its derivative is injective at every point. -/
theorem contMDiff_and_injective_mfderiv_embed :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ embed ∧
      ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) embed x) := by
  have := SmoothEmbedding.isManifold_real (OnePoint ℂ)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine SmoothEmbedding.contMDiff_and_injective_mfderiv continuous_embed
    (fun x z => (embed ((chartAt ℂ x).symm z) : EuclideanSpace ℝ (Fin 4)))
    (fun x => x.elim (stereoProj (-1)) fun _ => stereoProj 1)
    (fun x => ?_) (fun x => Eventually.of_forall fun z => rfl) (fun x => ?_) (fun x => ?_)
  · induction x using OnePoint.rec with
    | infty =>
      have h : (fun z : ℂ => ((embed ((chartAt ℂ (OnePoint.infty : OnePoint ℂ)).symm z) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) = fun w : ℂ =>
          !₂[-1 * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1), 0,
            2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1),
            -1 * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)] :=
        funext coe_embed_sphereInv
      rw [h]
      exact (contDiff_stereographic (-1)).contDiffAt
    | coe z₀ =>
      have h : (fun z : ℂ => ((embed ((chartAt ℂ (z₀ : OnePoint ℂ)).symm z) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) = fun w : ℂ =>
          !₂[1 * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1), 0,
            2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1),
            1 * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)] :=
        funext fun w => (coe_embed_coe w).trans (planeVec_eq w)
      rw [h]
      exact (contDiff_stereographic 1).contDiffAt
  · induction x using OnePoint.rec with
    | infty =>
      refine differentiableAt_stereoProj ?_
      rw [embed_infty, coe_zPt]
      norm_num
    | coe z₀ =>
      refine differentiableAt_stereoProj ?_
      have hp : (0 : ℝ) < ‖z₀‖ ^ 2 + 1 := by positivity
      rw [coe_embed_coe, planeVec_zero]
      field_simp
      norm_num
      exact hp.ne'
  · induction x using OnePoint.rec with
    | infty =>
      filter_upwards [chartInfty.open_source.mem_nhds
        (mem_chart_source ℂ (OnePoint.infty : OnePoint ℂ))] with y hy
      have hy' : y = sphereInv ((chartInfty y : ℂ) : OnePoint ℂ) := (chartInfty.left_inv hy).symm
      change stereoProj (-1) (embed y : EuclideanSpace ℝ (Fin 4)) = chartInfty y
      conv_lhs => rw [hy', coe_embed_sphereInv]
      exact stereoProj_stereographic (by norm_num) _
    | coe z₀ =>
      filter_upwards [chartZero.open_source.mem_nhds
        (mem_chart_source ℂ (z₀ : OnePoint ℂ))] with y hy
      have hy' : y = ((chartZero y : ℂ) : OnePoint ℂ) := (chartZero.left_inv hy).symm
      change stereoProj 1 (embed y : EuclideanSpace ℝ (Fin 4)) = chartZero y
      conv_lhs => rw [hy', coe_embed_coe, planeVec_eq]
      exact stereoProj_stereographic (by norm_num) _

end SphereDiagram

end HeegaardFloer
