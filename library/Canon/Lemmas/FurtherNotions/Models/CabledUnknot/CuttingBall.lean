/-
A ball that cuts nested round spheres in parallel discs.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.BallOfInverse
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DiscChart
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.RoundSpheres

/-!
# A ball across nested spheres

The coordinates in which parallels of the great circle bound parallel discs are carried to the half
space `x₂ > 0`, the discs to discs on round spheres about the origin.  The unit ball becomes a ball
that meets the spheres in parallel discs.

## Main definitions and results

* `FurtherNotions.nestPoint`: the points of the half space.
* `FurtherNotions.exists_cuttingBall`: the ball.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Set
open Lasagna Lasagna.TubeNeck
open Lasagna.SphereSquare (complexCoords)

noncomputable section

namespace FurtherNotions

/-- The radius of the sphere with the real coordinate `p`. -/
def nestRadius (r δ p : ℝ) : ℝ := r * Real.exp (δ * p)

/-- The point of the half space with the coordinates `q`: the first one is its direction, the real
part of the second one gives its distance from the origin in `x₃ = 0`, the imaginary part its
height. -/
def nestPoint (r δ κ : ℝ) (q : ℂ × ℂ) : Space :=
  !₂[nestRadius r δ q.2.re * (discScale q.1)⁻¹ * q.1.re,
    nestRadius r δ q.2.re * (discScale q.1)⁻¹ * q.1.im,
    nestRadius r δ q.2.re * (discScale q.1)⁻¹, κ * q.2.im]

/-- The coordinates of a point of the half space. -/
def nestCoord (r δ κ : ℝ) (y : Space) : ℂ × ℂ :=
  (⟨y 0 / y 2, y 1 / y 2⟩,
    ⟨Real.log ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / r ^ 2) / (2 * δ), y 3 / κ⟩)

variable {r δ κ : ℝ}

theorem nestRadius_pos (hr : 0 < r) (δ p : ℝ) : 0 < nestRadius r δ p := mul_pos hr (Real.exp_pos _)

theorem nestPoint_sq (r δ κ : ℝ) (q : ℂ × ℂ) : nestPoint r δ κ q 0 ^ 2 + nestPoint r δ κ q 1 ^ 2 +
    nestPoint r δ κ q 2 ^ 2 = nestRadius r δ q.2.re ^ 2 := by
  have h := discScale_sq q.1
  have h0 := (discScale_pos q.1).ne'
  have hn : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [nestPoint, Matrix.cons_val]
  have e : (discScale q.1)⁻¹ ^ 2 * (1 + ‖q.1‖ ^ 2) = 1 := by
    rw [← h, ← mul_pow, inv_mul_cancel₀ h0, one_pow]
  rw [hn] at e
  linear_combination nestRadius r δ q.2.re ^ 2 * e

theorem nestCoord_nestPoint (hr : 0 < r) (hδ : δ ≠ 0) (hκ : κ ≠ 0) (q : ℂ × ℂ) :
    nestCoord r δ κ (nestPoint r δ κ q) = q := by
  have h2 : nestRadius r δ q.2.re * (discScale q.1)⁻¹ ≠ 0 :=
    mul_ne_zero (nestRadius_pos hr _ _).ne' (inv_ne_zero (discScale_pos _).ne')
  rw [nestCoord, nestPoint_sq]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · exact mul_div_cancel_left₀ _ h2
  · exact mul_div_cancel_left₀ _ h2
  · show Real.log (nestRadius r δ q.2.re ^ 2 / r ^ 2) / (2 * δ) = _
    rw [nestRadius, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne'), Real.log_pow,
      Real.log_exp]
    push_cast
    field_simp
  · exact mul_div_cancel_left₀ _ hκ

theorem contDiff_nestPoint (r δ κ : ℝ) : ContDiff ℝ ∞ (nestPoint r δ κ) := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => nestRadius r δ q.2.re :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
      (Complex.reCLM.contDiff.comp contDiff_snd)))
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => nestRadius r δ q.2.re * (discScale q.1)⁻¹ :=
    h1.mul ((contDiff_discScale.comp contDiff_fst).inv fun q => (discScale_pos _).ne')
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact h2.mul (Complex.reCLM.contDiff.comp contDiff_fst)
  · exact h2.mul (Complex.imCLM.contDiff.comp contDiff_fst)
  · exact h2
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)

theorem contDiffOn_nestCoord (hr : 0 < r) (δ κ : ℝ) :
    ContDiffOn ℝ ∞ (nestCoord r δ κ) {y | 0 < y 2} := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : Space => y i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  have hc : ∀ {f g : Space → ℝ}, ContDiffOn ℝ ∞ f {y | 0 < y 2} → ContDiffOn ℝ ∞ g {y | 0 < y 2} →
      ContDiffOn ℝ ∞ (fun y => (⟨f y, g y⟩ : ℂ)) {y | 0 < y 2} := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hf.prodMk hg)
  have h2 : ∀ y ∈ {y : Space | 0 < y 2}, y 2 ≠ 0 := fun y hy => ne_of_gt hy
  refine (hc ((hp 0).contDiffOn.div (hp 2).contDiffOn h2)
    ((hp 1).contDiffOn.div (hp 2).contDiffOn h2)).prodMk (hc (ContDiffOn.div_const
      (ContDiffOn.log (((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).div_const _
        ).contDiffOn fun y hy => ?_) _) ((hp 3).div_const _).contDiffOn)
  have : 0 < y 2 := hy
  positivity

/-- The reflection in the last coordinate conjugates the coordinate of the discs. -/
theorem flipCoord_discMap (q : ℂ × ℂ) :
    flipCoord 3 (discMap q) = discMap (q.1, (starRingEnd ℂ) q.2) := by
  have h : ∀ q : ℂ × ℂ, complexCoords.symm q = !₂[q.1.re, q.1.im, q.2.re, q.2.im] := fun _ => rfl
  have hs : discScale ((starRingEnd ℂ) q.2) = discScale q.2 := by
    rw [discScale, discScale, Complex.norm_conj]
  ext i
  rw [flipCoord_apply, discMap, discMap, h, h]
  simp only [hs]
  fin_cases i <;> simp

/-- **The ball** that meets the spheres in parallel discs. -/
theorem exists_cuttingBall (hr : 0 < r) (hδ : δ ≠ 0) (hκ : κ ≠ 0) :
    ∃ (b : Ball (Manifold.Orientation.euclidean 4)) (κ' : ℝ), (κ' = κ ∨ κ' = -κ) ∧
      ∀ q, b.toFun (discMap q) = nestPoint r δ κ' q := by
  obtain ⟨S, b, hS, hb⟩ := exists_ball_of_leftInverse 3 (φ := nestPoint r δ κ ∘ discCoord)
    (g := discMap ∘ nestCoord r δ κ) isOpen_univ (subset_univ _)
    ((contDiff_nestPoint r δ κ).comp contDiff_discCoord).contDiffOn
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 4) : Space →L[ℝ] ℝ).continuous)
    (fun x _ => mul_pos (nestRadius_pos hr _ _) (inv_pos.2 (discScale_pos _)))
    (contDiff_discMap.comp_contDiffOn (contDiffOn_nestCoord hr δ κ)) fun x _ => by
      rw [Function.comp_apply, Function.comp_apply, nestCoord_nestPoint hr hδ hκ, discMap_discCoord]
  rcases hS with rfl | rfl
  · refine ⟨b, κ, .inl rfl, fun q => ?_⟩
    rw [hb, ContinuousLinearMap.id_apply, Function.comp_apply, discCoord_discMap]
  · refine ⟨b, -κ, .inr rfl, fun q => ?_⟩
    rw [hb, flipCoord_discMap, Function.comp_apply, discCoord_discMap]
    simp [nestPoint]

end FurtherNotions

end
