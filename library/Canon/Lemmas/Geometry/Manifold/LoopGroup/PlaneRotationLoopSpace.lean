/-
The plane with its rotations by right angles as a loop group space.
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneRotation

/-!
# The plane as a Hamiltonian loop group space

The loops act on the plane through the rotation that is their value at `0`.

## Main results

* `LieGroup.PlaneRotation.isHamiltonianLoopSpace`: the model.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.PlaneRotation

attribute [local instance] rotCharts lieGroup_rot

variable [MulAction Rot Plane] (hact : ∀ g : Rot, ∃ L : Plane →L[ℝ] Plane,
  (∀ v, g • v = L v) ∧ ∀ ε, Manifold.pullback (𝓡 2) (𝓡 2) L (area ε) = area ε)
include hact

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The plane with the area form, the action through the value at `0` and the zero moment map is
a Hamiltonian loop group space. -/
theorem isHamiltonianLoopSpace {ε : ℝ} (hε : ε ≠ 0) :
    letI := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
    IsHamiltonianLoopSpace (𝓡 2) rotForm (area ε)
      (fun _ : Plane => (0 : LoopConnection (EuclideanSpace ℝ (Fin 0)) s)) := by
  let := MulAction.compHom Plane (SobolevLoop.evalHom (E := EuclideanSpace ℝ (Fin 0))
      (G := Rot) (s := s) (0 : AddCircle (1 : ℝ)))
  have : Subsingleton (LoopConnection (EuclideanSpace ℝ (Fin 0)) s) :=
    LoopGauge.subsingleton_vec _
  have : Subsingleton (LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s) := LoopGauge.subsingleton_vec _
  constructor
  · infer_instance
  · infer_instance
  · exact ⟨((contMDiff_smul hact).comp
      (((SobolevLoop.contMDiff_evalHom (0 : AddCircle (1 : ℝ))).comp contMDiff_fst).prodMk
        contMDiff_snd)).congr fun p => rfl⟩
  · exact isSmoothForm_area ε
  · exact contMDiff_const
  · exact fun γ x => Subsingleton.elim _ _
  · intro γ
    obtain ⟨L, hL, h⟩ := hact (SobolevLoop.evalHom 0 γ)
    rw [show (fun x : Plane => γ • x) = L from funext hL]
    exact h ε
  · exact funext fun x => threeForm_eq x _ _
  · intro ξ x v
    rw [show ξ = 0 from Subsingleton.elim (α := LoopAlgebra (EuclideanSpace ℝ (Fin 0)) s) _ _,
      generatingVectorField, map_zero, map_zero]
    refine ((area ε x).map_coord_zero 0 rfl).trans ?_
    simp only [loopPairing, map_zero]
    exact (map_zero _).symm
  · exact fun x v h => eq_zero_of_area hε x v h

end LieGroup.PlaneRotation
