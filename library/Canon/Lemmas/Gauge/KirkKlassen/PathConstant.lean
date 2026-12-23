/-
A circle-valued function with differential `-2 b da` along a connected family of points.
-/
import Canon.Lemmas.Analysis.PiecewiseStieltjes
import Canon.Lemmas.Analysis.PrimitiveNullCircle

/-!
# The integral formula along a connected family

Let `x` map a connected compact space `X` with a time `τ` into a finite-dimensional space on
which two coordinates `a` and `b` are `α (τ p)` and `β (τ p)` at `x p`, for piecewise `C¹`
functions.  If `Φ : X → ℝ / ℤ` is, near each point, the class of a smooth function of `x p` with
differential `-2 b da` at these points, then `Φ q - Φ p` is the class of `-2 ∫ β α'` from `τ p` to
`τ q`.  The points need not move continuously with the time.

## Main results

* `Gauge.sub_eq_neg_two_integral_of_locally_primitive`.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Gauge

universe u v

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The integral formula along a connected family.** -/
theorem sub_eq_neg_two_integral_of_locally_primitive {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : IsPiecewiseContDiffOn α a b) (hβ : IsPiecewiseContDiffOn β a b) {τ : X → ℝ}
    (hτ : Continuous τ) (hτI : ∀ p, τ p ∈ Icc a b) {x : X → E} (hx : Continuous x)
    (ca cb : E →L[ℝ] ℝ) (ha : ∀ p, ca (x p) = α (τ p)) (hb : ∀ p, cb (x p) = β (τ p))
    {Φ : X → AddCircle (1 : ℝ)}
    (hloc : ∀ p₀, ∃ (U : Set E) (F : E → ℝ), IsOpen U ∧ x p₀ ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ p, x p ∈ U → Φ p = F (x p) ∧ fderiv ℝ F (x p) = (-2 * cb (x p)) • ca) (p q : X) :
    Φ q - Φ p =
      ((-2 * ((∫ r in a..τ q, β r * deriv α r) - ∫ r in a..τ p, β r * deriv α r) : ℝ) :
        AddCircle (1 : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨hJ, C, hC⟩ := IsPiecewiseContDiffOn.exists_intervalIntegral_estimate hab hα hβ
  let G : ℝ → ℝ := fun t => -2 * ∫ r in a..t, β r * deriv α r
  have hG : Continuous fun p => G (τ p) :=
    (continuousOn_const.mul hJ).comp_continuous hτ hτI
  let ψ : X → AddCircle (1 : ℝ) := fun p => Φ p - (G (τ p) : AddCircle (1 : ℝ))
  choose U F hU hxU hF hΦ using hloc
  have hψ : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    have h1 : ContinuousAt (fun p => ((F p₀ (x p) - G (τ p) : ℝ) : AddCircle (1 : ℝ))) p₀ :=
      (AddCircle.continuous_mk' _).continuousAt.comp
        ((((hF p₀).continuousOn.continuousAt ((hU p₀).mem_nhds (hxU p₀))).comp
          hx.continuousAt).sub hG.continuousAt)
    refine h1.congr ?_
    filter_upwards [hx.continuousAt ((hU p₀).mem_nhds (hxU p₀))] with p hp
    simp only [ψ, (hΦ p₀ p hp).1, AddCircle.coe_sub]
  obtain ⟨c, hc⟩ := PrimitiveNullImage.exists_eq_const.{u} (G := G) (τ := τ) hψ fun p₀ => by
    refine ⟨x ⁻¹' U p₀, hx.continuousAt ((hU p₀).mem_nhds (hxU p₀)), E, inferInstance,
      inferInstance, inferInstance, U p₀, F p₀, fun v => -2 * cb v, ca, fun y => x y, Icc a b,
      fun t => -2 * β t, α, 2 * C, ?_, fun y => ?_⟩
    · refine ⟨hU p₀, hF p₀, (contDiff_const.mul cb.contDiff).contDiffOn, ca.contDiff.contDiffOn,
        fun y => y.2, fun y => ?_, fun y => hτI y, Metric.isBounded_Icc a b,
        fun y => by simp only [hb], fun y => ha y, fun s hs t ht => ?_, fun s hs t ht => ?_⟩
      · rw [ContinuousLinearMap.fderiv]
        exact (hΦ p₀ y y.2).2
      · nlinarith [(hC s hs t ht).1, abs_nonneg (α t - α s)]
      · simp only [G]
        rw [(show ∀ J J' : ℝ, -2 * J - -2 * J' - -2 * β s * (α t - α s) =
          -2 * (J - J' - β s * (α t - α s)) from fun J J' => by ring), abs_mul, abs_neg, abs_two,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC s hs t ht).2 two_pos.le
    · simp only [ψ, (hΦ p₀ y y.2).1, AddCircle.coe_sub]
  have h := (hc q).trans (hc p).symm
  simp only [ψ] at h
  rw [mul_sub, AddCircle.coe_sub]
  exact sub_eq_sub_iff_sub_eq_sub.1 h

end Gauge
