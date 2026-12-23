/-
Loop group spaces of the one-point group.
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneForm
import Canon.Lemmas.Manifold.DeRhamHomotopy

/-!
# Loop group spaces of the one-point group

The loops of the one-point group are one point, and so are its connections. What is left of a
Hamiltonian loop group space is a smooth closed weakly nondegenerate two-form on a Banach manifold.

## Main results

* `FurtherNotions.LoopGroup.isHamiltonianLoopSpace_unit_iff`: these are the weakly symplectic manifolds.
-/

open SobolevCircle LieGroup
open scoped Manifold ContDiff

noncomputable section

universe v w

set_option maxSynthPendingDepth 3

namespace FurtherNotions.LoopGroup

attribute [local instance] LoopGauge.unitCharts LoopGauge.lieGroup_unit

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The loops of the one-point group are one point, so every action of them is trivial. -/
theorem smul_eq_of_unit {N : Type v} [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) N]
    (γ : SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) (x : N) : γ • x = x := by
  rw [show γ = 1 from SobolevLoop.ext fun _ => rfl, one_smul]

variable {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) {N : Type v} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [MulAction (SobolevLoop (EuclideanSpace ℝ (Fin 0)) Unit s) N]

/-- For the one-point group the Hamiltonian loop group spaces are the Banach manifolds with a smooth
closed weakly nondegenerate two-form. -/
theorem isHamiltonianLoopSpace_unit_iff (σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    (Ψ : N → LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :
    IsHamiltonianLoopSpace J LoopGauge.unitForm σ Ψ ↔
      CompleteSpace F ∧ BoundarylessManifold J N ∧ Manifold.IsSmoothForm J σ ∧
        Manifold.extDeriv J σ = 0 ∧
          ∀ (x : N) (v : TangentSpace J x), (∀ w, σ x ![v, w] = 0) → v = 0 := by
  have hc : Subsingleton (LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :=
    LoopGauge.subsingleton_vec _
  have ha : Subsingleton (LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s) := LoopGauge.subsingleton_vec _
  refine ⟨fun h => ⟨h.completeSpace, h.boundarylessManifold, h.isSmoothForm, h.extDeriv_eq_zero,
    h.eq_zero_of_forall⟩, fun ⟨hF, hN, h₁, h₂, h₃⟩ => ?_⟩
  exact
  { completeSpace := hF
    boundarylessManifold := hN
    contMDiffSMul := ⟨contMDiff_snd.congr fun p => smul_eq_of_unit p.1 p.2⟩
    isSmoothForm := h₁
    contMDiff_momentMap := contMDiff_const.congr fun x => Subsingleton.elim (Ψ x) 0
    momentMap_smul := fun _ _ => Subsingleton.elim _ _
    pullback_smul := fun γ => by
      rw [show (fun x : N => γ • x) = id from funext (smul_eq_of_unit γ)]
      exact Manifold.pullback_id _
    extDeriv_eq_zero := h₂
    apply_generatingVectorField := fun ξ x v => by
      rw [show ξ = 0 from ha.elim _ _, generatingVectorField, map_zero, map_zero]
      refine ((σ x).map_coord_zero 0 rfl).trans ?_
      simp only [loopPairing, map_zero]
      exact (map_zero _).symm
    eq_zero_of_forall := h₃ }

end FurtherNotions.LoopGroup
