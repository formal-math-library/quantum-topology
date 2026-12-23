/-
A wrong limit on the product cylinder over the flat torus.
-/
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Cobordism

/-!
# The index asks for the limits

On the product cylinder over the flat torus the product connection, constant in time, does not
tend to another constant flat connection.  The linearised equation does not see the limits, as
there is no perturbation, but with that connection as a limit the triple has no index.

## Main results

* `GaugeAnalysis.WebObstructed.turnedConnection_mem_criticalSet`: the other connection is critical.
* `GaugeAnalysis.WebObstructed.not_isAsymptotic_turned`: it is no limit of the product connection.
* `GaugeAnalysis.WebObstructed.solvesLinearized_turned_iff`: the linearised equation is unchanged.
* `GaugeAnalysis.WebObstructed.not_hasIndex_turned`: with it as a limit there is no index.
-/

open Set Filter InstantonWeb
open scoped Manifold ContDiff Topology
open InstantonFloer.Admissible.TorusModel
open GaugeAnalysis.WebProductCylinder (cobordism marked noPerturbation)

noncomputable section

namespace GaugeAnalysis.WebObstructed

/-- The constant components of the other connection. -/
def turnComponents : Fin 3 → End3 := ![so3 1 0 0, so3 0 0 0, so3 0 0 0]

/-- A constant flat connection on the trivial bundle other than the product connection. -/
def turnedConnection : MarkedConnection atlas (∅ : Set Torus) (∅ : Set Torus) where
  bundle := bundle
  form := constOne turnComponents
  isConnection := by
    obtain ⟨h1, h2, h3, h4⟩ := isOneForm_constOne
      (show ∀ μ, star (turnComponents μ) = -turnComponents μ by
        intro μ; fin_cases μ <;> exact star_so3 _ _ _)
    exact ⟨h1, h2, h3, fun i j V ψ hl r hr hf μ => by
      simpa [bundle, pderiv] using h4 i j V ψ hl r hr hf μ⟩
  spin := productConnection.spin
  isMarking := productConnection.isMarking

/-- It is critical. -/
theorem turnedConnection_mem_criticalSet :
    turnedConnection.form ∈
      criticalForms metric (noPerturbation atlas ∅ ∅) turnedConnection.spin := by
  refine (mem_criticalSet_nil_iff metric turnedConnection.spin).2
    ⟨turnedConnection.isConnection, fun i x hx μ ν => ?_⟩
  have hd : ∀ κ τ, pderiv κ (fun y => constOne turnComponents i y τ) x = 0 := fun κ τ =>
    pderiv_eq_zero (fun y hy => constOne_apply _ hy τ) hx κ
  simp only [turnedConnection, curvature, constOne_apply _ hx, hd]
  fin_cases μ <;> fin_cases ν <;> simp [turnComponents, so3_zero]

/-- The product connection does not tend to it. -/
theorem not_isAsymptotic_turned :
    ¬ torusCylinder.right.IsAsymptotic (marked productConnection) turnedConnection (Ici 2) :=
      fun h => by
  obtain ⟨δ, hδ, hb⟩ := h.2.2.2
  obtain ⟨K, hK⟩ := hb (0 : Coord 3) {0} isCompact_singleton
    (singleton_subset_iff.2 (self_mem_domain 0)) 0
  have hg : 0 < ‖so3 1 0 0‖ := norm_pos_iff.2 fun e => by
    have := (so3_injective (e.trans so3_zero.symm)).1
    norm_num at this
  have hb' : ∀ t, 2 ≤ t → ‖so3 1 0 0‖ ≤ K * Real.exp (-δ * t) := fun t ht => by
    have ht1 : t ∈ Ioi (1 : ℝ) := show 1 < t by linarith
    have h1 := (hK t ht 0 rfl).2 0
    rw [norm_iteratedFDeriv_zero] at h1
    change ‖((WebProductCylinder.productEnd metric (some true)).slice
      (WebProductCylinder.form productConnection.form) t -
        turnedConnection.form) (0 : Coord 3) 0 0‖ ≤ _ at h1
    rw [WebProductCylinder.slice_form (some true) ht1] at h1
    change ‖(0 : End3) - constOne turnComponents (0 : Coord 3) 0 0‖ ≤ _ at h1
    rw [constOne_apply _ (self_mem_domain _)] at h1
    simpa [turnComponents, abs_of_nonneg (show (0 : ℝ) ≤ t by linarith)] using h1
  have hlim : Tendsto (fun t => K * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -δ < 0 by linarith))).const_mul K
  exact not_le.2 hg (ge_of_tendsto hlim ((eventually_ge_atTop 2).mono hb'))

/-- Without perturbation the linearised equation does not depend on the limits. -/
theorem solvesLinearized_turned_iff
    {u : FrameOneForm torusCylinder.atlas}
    {v : FrameZeroForm torusCylinder.atlas × FrameTwoForm torusCylinder.atlas} :
    torusCylinder.SolvesLinearized
        (marked productConnection, productConnection, turnedConnection) u v ↔
      torusCylinder.SolvesLinearized
        (marked productConnection, productConnection, productConnection) u v :=
  Iff.rfl

/-- With it as a limit the product connection has no index. -/
theorem not_hasIndex_turned (d : ℤ) :
    ¬ torusCylinder.HasIndex
      (marked productConnection, productConnection, turnedConnection) d :=
  fun h => not_isAsymptotic_turned h.1.2.2.2

end GaugeAnalysis.WebObstructed

end
