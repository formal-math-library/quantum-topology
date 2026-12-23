/-
Frames over a strip with prescribed frames over two sides.
-/
import Canon.Lemmas.Manifold.FrameBundleTransport
import Canon.Lemmas.FurtherNotions.SpinReduction.FrameAction
import Canon.Lemmas.SpinTQFT.Rigid.Coordinates
import Canon.Lemmas.Topology.HomotopyLiftLocal

/-!
# Frames over a strip

A map of the square into an oriented manifold lifts to the bundle of positively oriented frames, and
the lift can be prescribed over two opposite sides, because the frames at a point form a path
connected space.

## Main result

* `Published2.Links.FrameSign.exists_frames_of_sides`
-/

open Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **Frames over a strip.**  Frames over two opposite sides of a strip in an oriented manifold
extend to frames over the strip. -/
theorem exists_frames_of_sides (Λ : C(unitInterval × unitInterval, M))
    (e₀ e₁ : C(unitInterval, OrientedFrameBundle o)) (h₀ : ∀ t, proj (e₀ t) = Λ (0, t))
    (h₁ : ∀ t, proj (e₁ t) = Λ (1, t)) :
    ∃ S : C(unitInterval × unitInterval, OrientedFrameBundle o),
      (∀ z, proj (S z) = Λ z) ∧ (∀ t, S (0, t) = e₀ t) ∧ ∀ t, S (1, t) = e₁ t := by
  -- frames over the strip with the prescribed frames over the first side
  obtain ⟨S₀, hS0, hS⟩ := ContinuousMap.exists_lift_homotopy_of_forall_local
    (π := fun q : OrientedFrameBundle o => proj q) (exists_isOpen_transport o)
    (Λ.comp ⟨Prod.swap, continuous_swap⟩) e₀ h₀
  -- the matrices that carry these frames to the prescribed ones over the second side
  have hp : ∀ t, proj (S₀ (t, 1)) = proj (e₁ t) := fun t => (hS (t, 1)).trans (h₁ t).symm
  let g (t : unitInterval) : Matrix.DetPos (Fin (Module.finrank ℝ E)) :=
    coordinates ⟨(S₀ (t, 1), e₁ t), hp t⟩
  have hg : Continuous g := continuous_coordinates.comp (Continuous.subtype_mk (by fun_prop) _)
  -- a path from the inverse of the first of these matrices to the identity
  obtain ⟨B, hB⟩ : ∃ B, B * g 0 = 1 := by
    have hdet : 0 < (g 0).1.det := (g 0).2
    refine ⟨⟨(g 0).1⁻¹, ?_⟩, Subtype.ext (Matrix.nonsing_inv_mul _ hdet.ne'.isUnit)⟩
    change 0 < ((g 0).1⁻¹).det
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 hdet
  have hJ := Matrix.joinedIn_detPos_one B.2
  let δ (s : unitInterval) : Matrix.DetPos (Fin (Module.finrank ℝ E)) :=
    ⟨hJ.somePath s, hJ.somePath_mem s⟩
  have hδ : Continuous δ := hJ.somePath.continuous.subtype_mk _
  have hδ0 : δ 0 = B := Subtype.ext hJ.somePath.source
  have hδ1 : δ 1 = 1 := Subtype.ext hJ.somePath.target
  have hc : Continuous fun z : unitInterval × unitInterval =>
      (S₀ (z.2, z.1), δ z.1 * g (z.1 * z.2)) := by fun_prop
  refine ⟨⟨fun z => frameOfMatrix (S₀ (z.2, z.1)) (δ z.1 * g (z.1 * z.2)),
    FurtherNotions.SpinReduction.continuous_frameOfMatrix.comp hc⟩, fun z => hS (z.2, z.1),
    fun t => ?_, fun t => ?_⟩
  · change frameOfMatrix (S₀ (t, 0)) (δ 0 * g (0 * t)) = e₀ t
    rw [zero_mul, hδ0, hB, frameOfMatrix_one, hS0]
  · change frameOfMatrix (S₀ (t, 1)) (δ 1 * g (1 * t)) = e₁ t
    rw [one_mul, hδ1, one_mul]
    exact frameOfMatrix_coordinates ⟨(S₀ (t, 1), e₁ t), hp t⟩

end Published2.Links.FrameSign
