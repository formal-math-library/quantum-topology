/-
The normalised frame at a typical point and its charts about other points.
-/
import Canon.Lemmas.Kleinian.Deformation.Pullback
import Canon.Lemmas.Kleinian.Univalent.Growth
import Canon.Lemmas.Port.Topology.Plane.RiemannMap

/-!
# The normalised frame at a typical point

An affine map moves a typical point to `0`; then the domain is the image of a chart `f` of the unit
disc with `f 0 = 0` and `f' 0 = 1`, the differential is one at `0`, bounded on the image of each
smaller disc, and nearly aligned there with the invariant coefficient, also at all small scales
about `0`.  The chart about another point is the chart after a translation of the disc.

## Main definitions

* `Kleinian.Gluing.TypicalFrame`: the frame.
* `Kleinian.Gluing.recentredChart`: the chart about a point.
-/

open Complex Metric Set MeasureTheory Kleinian.Deformation
open scoped ComplexConjugate ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The chart `f` of a domain, moved by a translation of the disc to have the centre at `v`. -/
def recentredChart (f : ℂ → ℂ) (v : ℂ) : ℂ → ℂ :=
  f ∘ Port.discShift (-v)

variable {f : ℂ → ℂ} {v z : ℂ}

/-- The centre of the chart about `v` goes to `f v`. -/
theorem recentredChart_zero (f : ℂ → ℂ) (v : ℂ) : recentredChart f v 0 = f v := by
  simp [recentredChart, Port.discShift]

/-- Translating the disc back. -/
theorem discShift_neg_discShift (hv : ‖v‖ < 1) (hz : ‖z‖ < 1) :
    Port.discShift (-v) (Port.discShift v z) = z := by
  have h1 := Port.one_sub_conj_mul_ne_zero hv hz
  have h2 := Port.one_sub_conj_mul_ne_zero hv hv
  rw [Port.discShift, Port.discShift]
  simp only [map_neg, neg_mul, sub_neg_eq_add]
  rw [div_add' _ _ _ h1, mul_div_assoc', one_add_div h1, div_div_div_cancel_right₀ h1,
    div_eq_iff (by intro h; exact h2 (by linear_combination h))]
  ring

/-- The chart about `v` is holomorphic and injective, with the same image. -/
theorem recentredChart_spec (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    (hv : ‖v‖ < 1) :
    DifferentiableOn ℂ (recentredChart f v) (ball 0 1) ∧ InjOn (recentredChart f v) (ball 0 1) ∧
      recentredChart f v '' ball 0 1 = f '' ball 0 1 := by
  have hv' : ‖-v‖ < 1 := by rwa [norm_neg]
  have hmap : MapsTo (Port.discShift (-v)) (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (Port.norm_discShift_lt_one hv' (mem_ball_zero_iff.1 hz))
  refine ⟨hf.comp (fun z hz =>
    (Port.hasDerivAt_discShift hv' (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt)
    hmap, hinj.comp (Port.injOn_discShift hv') hmap, ?_⟩
  rw [recentredChart, image_comp]
  refine congrArg (f '' ·) (Subset.antisymm hmap.image_subset fun z hz => ?_)
  exact ⟨Port.discShift v z, mem_ball_zero_iff.2 (Port.norm_discShift_lt_one hv
    (mem_ball_zero_iff.1 hz)), discShift_neg_discShift hv (mem_ball_zero_iff.1 hz)⟩

/-- The derivative of the chart about `v` at the centre. -/
theorem deriv_recentredChart_zero (hf : DifferentiableOn ℂ f (ball 0 1)) (hv : ‖v‖ < 1) :
    deriv (recentredChart f v) 0 = deriv f v * ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : HasDerivAt (Port.discShift (-v))
      ((1 - conj (-v) * -v) / (1 - conj (-v) * 0) ^ 2) 0 :=
    Port.hasDerivAt_discShift (by rwa [norm_neg]) (by simp)
  have h0 : Port.discShift (-v) 0 = v := by simp [Port.discShift]
  have h2 : HasDerivAt f (deriv f v) (Port.discShift (-v) 0) := by
    rw [h0]
    exact (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv))).hasDerivAt
  rw [recentredChart, (h2.comp 0 h1).deriv, map_neg, neg_mul_neg, ← normSq_eq_conj_mul_self,
    normSq_eq_norm_sq]
  push_cast
  ring

/-- The normalised frame at a typical point: the chart `f` of the domain, the differential `φ` and
the coefficient `μ`, invariant under the elements of `Γ`; the bounds are given by `C`, the loss by
`η`. -/
structure TypicalFrame (C : ℝ → ℝ) (η : ℝ) (Γ : Set SL(2, ℂ)) (f φ μ : ℂ → ℂ) : Prop where
  /-- The chart is holomorphic. -/
  differentiableOn_chart : DifferentiableOn ℂ f (ball 0 1)
  /-- The chart is injective. -/
  injOn_chart : InjOn f (ball 0 1)
  /-- The typical point is the origin. -/
  chart_zero : f 0 = 0
  /-- The scale at the typical point is one. -/
  deriv_chart_zero : deriv f 0 = 1
  /-- The differential is holomorphic on the domain. -/
  differentiableOn : DifferentiableOn ℂ φ (f '' ball 0 1)
  /-- It is one at the typical point. -/
  apply_zero : φ 0 = 1
  /-- It is bounded on the image of each smaller disc. -/
  norm_le : ∀ r < (1 : ℝ), ∀ u ∈ closedBall (0 : ℂ) r, ‖φ (f u)‖ ≤ C r
  /-- The coefficient is measurable. -/
  measurable : Measurable μ
  /-- It has modulus at most one. -/
  norm_coefficient_le : ∀ z, ‖μ z‖ ≤ 1
  /-- It is invariant. -/
  invariant : ∀ g ∈ Γ, μ =ᵐ[volume] beltramiPullback g μ
  /-- The loss on the image of each smaller disc is small. -/
  loss_le : ∀ r < (1 : ℝ), ∫⁻ z in f '' ball 0 r, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤
    ENNReal.ofReal (C r * η)
  /-- And so it is at all small scales about the typical point. -/
  loss_scale_le : ∀ ρ, 0 < ρ → ρ ≤ 1 / 640 →
    ∫⁻ z in ball 0 ρ, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤ ENNReal.ofReal (C 0 * η * ρ ^ 2)

end Kleinian.Gluing
