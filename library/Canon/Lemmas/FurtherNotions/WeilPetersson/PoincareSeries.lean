/-
The quadratic differential of a closed geodesic.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.AxisSide
import Canon.Lemmas.FurtherNotions.WeilPetersson.Translates
import Canon.FurtherNotions.WeilPetersson
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The series of a closed geodesic

A deck transformation `g` of a hyperbolic surface with an axis has the series `Σ 1 / ξ(z)²` over the
translates of the axis, where `ξ` is the field of the translations along the translate.  The norms
of its terms are `1 / cosh² d` over `y²`, for the distance `d` of `z` from the translate.  So the
sum is a quadratic differential of bounded norm.  Up to a factor it is the derivative of the length
of the closed geodesic.

## Main definitions and statements

* `FurtherNotions.WeilPetersson.axisSeries`: the series.
* `FurtherNotions.WeilPetersson.isZeroAt_of_bounded`: functions of bounded norm vanish at the cusps.
* `FurtherNotions.WeilPetersson.exists_quadraticDifferential`: the quadratic differential.

## See more

* S. Wolpert, *The Fenchel–Nielsen deformation*, Ann. of Math. 115 (1982).
-/

open UpperHalfPlane Matrix Teichmuller
open scoped MatrixGroups ModularForm Manifold

noncomputable section

namespace FurtherNotions.WeilPetersson

/-- The action of a matrix on functions of weight `4`. -/
theorem slash_apply (f : ℍ → ℂ) (g : SL(2, ℝ)) (z : ℍ) :
    (f ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z = f (g • z) / denom g z ^ 4 := by
  rw [ModularForm.slash_apply, σ, if_pos (by simp)]
  simp [div_eq_mul_inv, _root_.zpow_neg]
  rfl

/-- The norm of functions of weight `4` is invariant. -/
theorem norm_slash_mul (f : ℍ → ℂ) (g : SL(2, ℝ)) (z : ℍ) :
    ‖(f ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z‖ * z.im ^ 2 = ‖f (g • z)‖ * (g • z).im ^ 2 := by
  have hd : 0 < ‖denom g z‖ := norm_pos_iff.2 (denom_ne_zero _ _)
  have him : (g • z).im = z.im / ‖denom g z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa using! UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
  rw [slash_apply, norm_div, norm_pow, him]
  field_simp

/-- A function of weight `4` whose norm `|f| y²` is bounded vanishes at the cusps. -/
theorem isZeroAt_of_bounded {f : ℍ → ℂ} {C : ℝ} (hC : ∀ z, ‖f z‖ * z.im ^ 2 ≤ C) (c : OnePoint ℝ) :
    c.IsZeroAt f 4 := by
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℝ), (g : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = c := by
    induction c using OnePoint.rec with
    | infty => exact ⟨1, by simp⟩
    | coe x =>
      let g : SL(2, ℝ) := ⟨!![x, -1; 1, 0], by simp [det_fin_two]⟩
      have h0 : (g : GL (Fin 2) ℝ) 0 0 = x := rfl
      have h1 : (g : GL (Fin 2) ℝ) 1 0 = 1 := rfl
      exact ⟨g, by rw [OnePoint.smul_infty_eq_ite, h0, h1]; simp⟩
  rw [OnePoint.isZeroAt_iff hg]
  have h : Filter.Tendsto (fun z : ℍ => C / z.im ^ 2) atImInfty (nhds 0) :=
    tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop two_ne_zero).comp Filter.tendsto_comap)
  refine squeeze_zero_norm (fun z => ?_) h
  rw [le_div_iff₀ (pow_pos z.im_pos 2), norm_slash_mul]
  exact hC _

/-- The weight of a geodesic is positive. -/
theorem axisWeight_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A 0 0 + A 1 1 = 0)
    (hA2 : 4 * A.det = -1) (z : ℍ) : 0 < axisWeight A z := by
  rw [axisWeight_eq hA hA2]
  positivity

variable {P : Type*} {A : P → Matrix (Fin 2) (Fin 2) ℝ}

/-- The sum of the inverse squares of the fields of translations along the geodesics of a
family. -/
def axisSeries (A : P → Matrix (Fin 2) (Fin 2) ℝ) (z : ℍ) : ℂ :=
  ∑' k, 1 / killing (A k) z ^ 2

/-- The norm of the terms of the series. -/
theorem norm_one_div_killing_sq (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℍ) :
    ‖1 / killing A z ^ 2‖ = axisWeight A z / z.im ^ 2 := by
  have := z.im_ne_zero
  rw [axisWeight, norm_div, norm_one, norm_pow]
  field_simp

/-- Bounded sums of weights converge. -/
theorem summable_axisWeight {C : ℝ}
    (hC : ∀ (z : ℍ) (F : Finset P), ∑ k ∈ F, axisWeight (A k) z ≤ C) (z : ℍ) :
    Summable fun k => axisWeight (A k) z :=
  summable_of_sum_le (fun k => by unfold axisWeight; positivity) (hC z)

/-- The series converges. -/
theorem hasSum_axisSeries {C : ℝ}
    (hC : ∀ (z : ℍ) (F : Finset P), ∑ k ∈ F, axisWeight (A k) z ≤ C) (z : ℍ) :
    HasSum (fun k => 1 / killing (A k) z ^ 2) (axisSeries A z) := by
  refine Summable.hasSum (.of_norm ?_)
  simp only [norm_one_div_killing_sq]
  exact (summable_axisWeight hC z).div_const _

/-- The sum of the series is bounded in norm. -/
theorem norm_axisSeries_le {C : ℝ}
    (hC : ∀ (z : ℍ) (F : Finset P), ∑ k ∈ F, axisWeight (A k) z ≤ C) (z : ℍ) :
    ‖axisSeries A z‖ * z.im ^ 2 ≤ C := by
  have h := (summable_axisWeight hC z).div_const (z.im ^ 2)
  rw [← le_div_iff₀ (pow_pos z.im_pos 2)]
  refine (tsum_of_norm_bounded h.hasSum fun k => (norm_one_div_killing_sq _ _).le).trans ?_
  rw [tsum_div_const]
  gcongr
  exact (summable_axisWeight hC z).tsum_le_of_sum_le (hC z)

/-- The sum of the series is holomorphic. -/
theorem mdifferentiable_axisSeries (hA : ∀ k, A k 0 0 + A k 1 1 = 0) (hA2 : ∀ k, 4 * (A k).det = -1)
    {C : ℝ} (hC : ∀ (z : ℍ) (F : Finset P), ∑ k ∈ F, axisWeight (A k) z ≤ C) :
    MDiff (axisSeries A) := by
  rw [mdifferentiable_iff]
  intro z₀ hz₀
  lift z₀ to ℍ using hz₀
  set U : Set ℂ := UpperHalfPlane.coe '' Metric.ball z₀ 1
  have hU : IsOpen U := isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hzU : (z₀ : ℂ) ∈ U := ⟨z₀, Metric.mem_ball_self one_pos, rfl⟩
  have hd : DifferentiableOn ℂ (fun w => ∑' k, 1 / killing (A k) w ^ 2) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun k => Real.exp 2 * axisWeight (A k) z₀ / (z₀.im / Real.exp 1) ^ 2)
      (((summable_axisWeight hC z₀).mul_left _).div_const _) (fun k => ?_) hU ?_
    · rintro _ ⟨w, -, rfl⟩
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold killing
      refine (differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 ?_)
      exact killing_ne_zero (hA k) (hA2 k) w.im_pos
    · rintro k _ ⟨w, hw, rfl⟩
      rw [norm_one_div_killing_sq]
      rw [Metric.mem_ball] at hw
      have h1 : z₀.im / Real.exp 1 ≤ w.im := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        refine (im_le_im_mul_exp_dist _ w).trans ?_
        rw [dist_comm]
        have := w.im_pos
        gcongr
      have h2 := axisWeight_le (hA k) (hA2 k) w z₀
      have := z₀.im_pos
      have := (axisWeight_pos (hA k) (hA2 k) z₀).le
      gcongr
      refine h2.trans ?_
      gcongr
      linarith
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (hd.differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hzU] with w hw
  obtain ⟨w, -, rfl⟩ := hw
  simp [axisSeries]

variable {G : Type*} [Group G] {N : G → SL(2, ℝ)} {S : Type*} {p : ℍ → S}

/-- **The series of a closed geodesic** is a quadratic differential. -/
theorem exists_quadraticDifferential [DiscreteTopology (deckGroup p)]
    (h : IsMatrixSystem N (deckGroup p)) {g : G} (hg : 2 < |N g 0 0 + N g 1 1|) :
    ∃ (Θ : QuadraticDifferential p) (C : ℝ),
      (∀ z : ℍ, HasSum (fun k => 1 / killing (translate N g k) z ^ 2) (Θ z)) ∧
      ∀ z, ‖Θ z‖ * z.im ^ 2 ≤ C := by
  obtain ⟨M, hM⟩ := h.exists_card_le hg
  have hA := fun k => (translate_trace_det hg k).1
  have hA2 := fun k => (translate_trace_det hg k).2
  obtain ⟨C, hC⟩ := exists_sum_axisWeight_le hA hA2 hM
  have hinv (a : G) : axisSeries (translate N g) ∣[(4 : ℤ)] (N a : GL (Fin 2) ℝ) =
      axisSeries (translate N g) := by
    ext z
    rw [slash_apply, axisSeries, axisSeries, ← tsum_div_const,
      ← (MulAction.toPerm a).tsum_eq (fun k => 1 / killing (translate N g k) (N a • z : ℍ) ^ 2 / _)]
    refine tsum_congr fun k => ?_
    have hd : denom (N a) z ≠ 0 := denom_ne_zero _ _
    have hk := killing_ne_zero (hA k) (hA2 k) z.im_pos
    rw [MulAction.toPerm_apply, h.translate_smul, killing_conj]
    field_simp
  refine ⟨⟨⟨axisSeries (translate N g), ?_⟩, mdifferentiable_axisSeries hA hA2 hC,
    fun _ => isZeroAt_of_bounded (norm_axisSeries_le hC) _⟩, C, hasSum_axisSeries hC,
    norm_axisSeries_le hC⟩
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨a, rfl | rfl⟩ := h.exists_eq γ hγ
  · exact hinv a
  · refine Eq.trans (funext fun z => ?_) (hinv a)
    have e := slash_apply (axisSeries (translate N g)) (-N a) z
    have e' := slash_apply (axisSeries (translate N g)) (N a) z
    refine e.trans (Eq.trans ?_ e'.symm)
    rw [neg_smul_eq]
    congr 1
    simp [denom]
    ring

end FurtherNotions.WeilPetersson
