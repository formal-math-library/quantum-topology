/-
Framings of the operators of the reducible critical points on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.VertexGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPath

/-!
# Framings of the operators of the sixteen critical classes

## Main result

* `TorusCube.exists_isFraming_endOperator`: the operator of a critical point has a framing.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Module Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open UniformSpace
open FurtherProofs FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed.Cylinder
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {p : ℍ[ℝ]} (hm : ∀ k, m k ≠ 0) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p) (h0 : s + ν ⬝ᵥ m + β ≠ 0)

include hm hp hs h0

/-- The operator of a critical point has a framing, for the measurable space of the slice. -/
private theorem exists_isFraming_datum :
    ∃ b : Border (ExtendedPath datum.Slice) (ExtendedPath datum.Slice),
      b.IsFraming (endOperator datum.isLocalFrameOn datum.field (cubePerturbation ν β)
        (cubePoint m 0 p)) (weightedPaths datum.Slice) (weightedPaths datum.Slice)
          (evalForms datum.Slice) := by
  have hn := contMDiff_direction datum.isLocalFrameOn datum.field datum.contMDiff_field
    datum.field_ne_zero
  have hT := solvableOperator_of_frame datum.contMDiff_field datum.field_ne_zero (hn := hn)
  obtain ⟨K, hK, N, hN, h1, h2⟩ := exists_haveOperators_datum (ν := ν) (β := β) (hT := hT)
    (IsConverging.const m) (IsConverging.const p) fun _ => hp
  obtain ⟨K', h⟩ := add_mem hK (smul_mem_convergingTerms isConverging_switchTime (sub_mem hN hK))
  obtain ⟨-, -, B, -, -, -, -, h3, h4⟩ := h.exists_isOrderZero
  refine SliceDatum.exists_isFraming h (fun τ x y => eq_zero_of_isWeakEigenvector_datum hm hp hs h0
    (h1 ⊤) fun v w => ?_) fun t v => h1.deform h2 _ t v
  rw [← Completion.inner_coe (K ⊤ v), ← Completion.inner_coe v, ← h4, h3]
  simp [InstantonKnot.switchTime]

/-- **The operator of a critical point has a framing.** -/
theorem exists_isFraming_endOperator [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)] :
    ∃ b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)),
      b.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (cubePoint m 0 p)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
          (evalForms (FlatTorus 3)) := by
  obtain rfl : i = borel _ := BorelSpace.measurable_eq
  exact exists_isFraming_datum hm hp hs h0

end FurtherTheory.TorusCube
