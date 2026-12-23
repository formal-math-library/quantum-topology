/-
The paths along the edges and turns of the cube move up to gauge.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.PhaseAction
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Turning

/-!
# The edge and turn paths move

## Main results

* `TorusCube.not_gauge_crossPath`, `TorusCube.not_gauge_turnPath`: the paths are not constant up to
  gauge.
-/

open scoped Manifold ContDiff Quaternion Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {k : Fin 3} {p x y : ℍ[ℝ]}

/-- Points of the path along an edge that differ by gauge agree in the form. -/
theorem crossForm_eq_of_gauge (hp : ‖p‖ = 1) {g : FlatTorus 3 → ℂ}
    (hg : g ∈ gaugeGroup (FlatTorus 3)) {t t' : ℝ} (h : crossPath m k p t =
      (crossPath m k p t').gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) g) :
    crossForm t = crossForm t' := by
  obtain ⟨-, -, -, h1, -⟩ := exists_phase_of_gauge hp hg h
  simpa using congrFun h1 k

/-- **The path along an edge moves** up to gauge. -/
theorem not_gauge_crossPath (hp : ‖p‖ = 1) : ¬ ∀ t, ∃ g ∈ gaugeGroup (FlatTorus 3),
    crossPath m k p t = (crossPath m k p 0).gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus
      (torusFrame 0) g := fun h => by
  have h1 (t : ℝ) : crossForm t = 0 :=
    have ⟨_, hg, h2⟩ := h t
    (crossForm_eq_of_gauge hp hg h2).trans crossForm_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_crossForm.2
    (tendsto_const_nhds.congr fun t => (h1 t).symm))

/-- **The path from one eigenspace to the other moves** up to gauge. -/
theorem not_gauge_turnPath (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ¬ ∀ t, ∃ g ∈ gaugeGroup (FlatTorus 3),
      turnPath m x y t = (turnPath m x y 0).gauge (e := torusFrame (d := 3)) isLocalFrameOn_torus
        (torusFrame 0) g := fun h => by
  have h1 (t : ℝ) : flowStable t = flowStable 0 := by
    obtain ⟨g, hg, h2⟩ := h t
    obtain ⟨z, hz, -, -, -, h3⟩ := exists_phase_of_gauge (norm_turnSpinor ex ey hx hy 0) hg h2
    have h4 (t : ℝ) : turnSpinor x y t + unitI * turnSpinor x y t * unitI =
        (2 * flowStable t) • x := by
      simp only [turnSpinor, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ex, ey]
      module
    have h5 := congrArg (fun q => ‖q + unitI * q * unitI‖) h3
    simp only [unitI_mul_mul_phase, ← add_mul, h4, norm_mul, norm_phase, hz, norm_smul, hx,
      mul_one] at h5
    rw [Real.norm_of_nonneg (flowStable_pos t).le, Real.norm_of_nonneg (flowStable_pos 0).le] at h5
    exact mul_left_cancel₀ (by norm_num) h5
  exact (flowStable_pos 0).ne' (tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (h1 t).symm)
    tendsto_flow_atTop.2)

end FurtherTheory.TorusCube
