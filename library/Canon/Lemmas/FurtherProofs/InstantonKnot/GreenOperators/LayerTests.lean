/-
Smooth functions on a wide strip which almost solve an equation with right-hand side in the layers.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneDense
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LayerSolutions

/-!
# Smooth solutions for right-hand sides in the layers

An operator on the strip `[0, 1] × ℝ` is continued to a wider strip, with walls in thin layers. If
the right-hand side vanishes on `[0, 1] × ℝ`, its equation has small smooth solutions, up to an
error which is as small as we like.

## Main result

* `FloerAnalysis.exists_isStripTest_near`: the solutions.
-/

open MeasureTheory Set Filter Complex
open scoped Topology BoundedContinuousFunction
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

/-- Sums of paths that are given by functions on the plane. -/
private theorem IsPlanePath.eq_add {d : ℕ} {α β : ℝ} {f g : ℂ → EuclideanSpace ℂ (Fin d)}
    {u v x : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath f u) (hv : IsPlanePath g v)
    (hx : IsPlanePath (fun z => f z + g z) x) : x = u + v := by
  refine Lp.ext ?_
  filter_upwards [hu, hv, hx, Lp.coeFn_add u v] with t h1 h2 h3 h4
  rw [h4, Pi.add_apply]
  refine Lp.ext ?_
  filter_upwards [h1, h2, h3, Lp.coeFn_add (u t) (v t)] with s e1 e2 e3 e4
  rw [e4, Pi.add_apply, e1, e2, e3]

/-- **Smooth solutions for right-hand sides in the layers** of a wide strip, up to small errors. -/
theorem exists_isStripTest_near (d : ℕ) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ)
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ε : ℝ}
    (hε : 0 < ε) : ∃ L₀ > 0,
    ∀ {r α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F}, 0 < r →
      α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖θ‖ ≤ A → ‖S‖ ≤ A →
      (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ).IsInvertible →
      (∀ x, ‖x‖ ≤ A * ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ x‖) →
        ∀ h : SquarePaths (IntervalFunctions d α β),
          (changeInterval α β 0 1).compLpL 2 volume h = 0 → ∀ τ > 0,
          ∃ (a : ℂ → EuclideanSpace ℂ (Fin d)) (x y : SquarePaths (IntervalFunctions d α β)),
            IsStripTest α β a ∧ IsPlanePath a x ∧ IsPlanePath (wideOperator S m c a) y ∧
              ‖x‖ ≤ ε * ‖h‖ + τ ∧ ‖y - h‖ ≤ τ := by
  obtain ⟨L₀, hL₀, h0⟩ := exists_isSlowTerm_solution d hK hκ A F hε
  refine ⟨L₀, hL₀, fun {r α β B m m' c c' S θ} hr hα hβ hw hθ hS hT hTA h hh τ hτ => ?_⟩
  have hαβ : α < β := by linarith [hα.2, hβ.1]
  obtain ⟨x₀, hx₀, hx₀'⟩ := h0 hr le_rfl hα hβ hw hθ hS hT hTA h hh
  have h1 : ∀ᶠ x in 𝓝 x₀, ‖timeGreen (intervalInverse α β) x‖ < ε * ‖h‖ + τ ∧
      ‖greenOperator (timeGreen (intervalInverse α β))
        (sliceTerm α β (wallField m c) + pageStripTerm α β S) x - h‖ < τ := by
    refine .and ?_ ?_
    · exact ((timeGreen (intervalInverse α β)).continuous.norm.tendsto x₀).eventually_lt_const
        (by linarith)
    · refine (((greenOperator (timeGreen (intervalInverse α β)) (sliceTerm α β (wallField m c) +
        pageStripTerm α β S)).continuous.sub continuous_const).norm.tendsto x₀).eventually_lt_const
          ?_
      rwa [Pi.sub_apply, hx₀, sub_self, norm_zero]
  obtain ⟨x, ⟨a, ha, hx⟩, hx1, hx2⟩ := (dense_isStripTest hαβ).inter_nhds_nonempty h1
  obtain ⟨u, u', y, hu, hu', hy, hd, hG⟩ := ha.exists_path hαβ
  obtain rfl := hu'.eq_add hy hx
  have h3 := hd.timeGreen_eq (isSymmetric_intervalInverse hαβ subset_rfl) hG
  rw [h3] at hx1
  refine ⟨a, u, _, ha, hu, isPlanePath_wideOperator hα.2 hβ.1 hu hu' hy, hx1.le, ?_⟩
  refine (congrArg (‖· - h‖) ?_).trans_le hx2.le
  rw [greenOperator, add_apply, ContinuousLinearMap.comp_apply, h3, ← add_assoc]
  rfl

end FloerAnalysis
