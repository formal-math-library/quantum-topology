/-
Trajectories with a time component of the connection, in temporal gauge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath

/-!
# The temporal gauge

A gauge transformation which depends on the time removes the time component of a connection on the
cylinder.  So the solutions of the flow equation for such connections are transforms of
trajectories.

## Main result

* `FurtherProofs.MonopoleKnot.exists_isFlowOn_of_gaugeVelocity`
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **The temporal gauge**: solutions of the flow equation for a connection with a time component
are transforms of trajectories. -/
theorem exists_isFlowOn_of_gaugeVelocity {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ t, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x →
      p t (gaugeField he u g x) = turnField he u g (p t x)) {J : Set ℝ} {c : ℝ → Y → ℝ}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
    (h : ∀ t ∈ J, gaugeVelocity he u c w t = -gradient he u (p t) (w t)) :
    ∃ (θ : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
      IsFlowOn he u p J z ∧ phaseTime θ = c ∧ turnPath he u θ 1 z = w := by
  let θ (t : ℝ) (y : Y) : ℝ := -(t * ∫ s in (0 : ℝ)..1, c (t * s) y)
  have hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2 :=
    (contMDiff_fst.mul (contMDiff_integral_scaled hc)).neg
  have hθc : phaseTime θ = c := funext fun t => funext fun y => by
    have h1 : Continuous fun s => c s y :=
      hc.continuous.comp (continuous_id.prodMk continuous_const)
    have h2 : HasDerivAt (fun t => t * ∫ s in (0 : ℝ)..1, c (t * s) y) (c t y) t := by
      refine (intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable 0 t)
        (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).congr_of_eventuallyEq
          (.of_forall fun t => ?_)
      simpa using intervalIntegral.smul_integral_comp_mul_left (f := fun s => c s y) (a := 0)
        (b := 1) (c := t)
    rw [phaseTime, h2.fun_neg.deriv, neg_neg]
  have hg : (1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
  have hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => -θ p.1 p.2 := hθ.neg
  let z := turnPath he u (fun t y => -θ t y) 1 w
  have hz : IsSmoothFamily z := isSmoothFamily_turnPath he hu hu0 hθ' hg hw
  have hθz : turnPath he u θ 1 z = w := funext fun t => by
    refine (gaugeField_gaugeField hu0 (phaseTurn_mem_gaugeGroup hθ hg t)
      (phaseTurn_mem_gaugeGroup hθ' hg t) (w t)).trans ?_
    have h1 (y : Y) : phaseTurn (fun t y => -θ t y) 1 t y * phaseTurn θ 1 t y = 1 := by
      simp [phaseTurn, ← Complex.exp_add, neg_div]
    simp only [h1, gaugeField_one]
  refine ⟨θ, z, hθ, ⟨hz, fun t ht => ?_⟩, hθc, hθz⟩
  have hgt := phaseTurn_mem_gaugeGroup hθ hg t
  have hzt := isSmoothField_slice hz t
  have h2 := gaugeVelocity_turnPath he hu0 hθ hg hz t
  rw [hθc, hθz, h t ht, ← hθz, turnPath, gradient_gaugeField_of_equivariant hu0
    (contMDiff_direction he u hu hu0) hgt hzt (hp t _ hgt _ hzt), ← turnField_neg] at h2
  have h3 := congrArg (turnField he u fun y => (phaseTurn θ 1 t y)⁻¹) h2
  have h4 (x : MonopoleFloer.Field Y) := turnField_inv (he := he) hu0 (inv_mem_gaugeGroup hgt) x
  simp only [inv_inv] at h4
  rw [h4, h4] at h3
  exact h3.symm

end FurtherProofs.MonopoleKnot
