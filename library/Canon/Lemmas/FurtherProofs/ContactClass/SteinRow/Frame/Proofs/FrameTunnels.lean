/-
The coordinates of the tunnels on the surface of a surgery on a binding.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Proofs.FillingTunnels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.PlacedFrame

/-!
# The tunnels in a frame

The bands of a frame about the tunnels are coordinates of the surface of the tube with tunnels.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_triangleCoordinates`: the coordinates.
-/

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open HeegaardFloer FarFloer.LensSpace
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S)

/-- The tunnels are charts off the reversed tube. -/
theorem isTunnelCharts : IsTunnelCharts (backTube B.tube).closedTube B.tunnel :=
  (closedTube_backTube B.tube).symm ▸ B.isPageTunnels.isTunnelCharts

/-- The tube preserves the orientation. -/
theorem preservesOrientation_tube : B.tube.PreservesOrientation X.orientation := fun i => by
  have h := Knot.Tube.scale_preservesOrientation S.isTwoHandle.1 (two_pos (α := ℝ)) i
  obtain rfl := Subsingleton.elim i 0
  convert h using 1
  funext p
  rw [Knot.Tube.scale_apply]
  push_cast
  exact B.tube_apply p.1 p.2

/-- The reversed tube preserves the opposite orientation. -/
theorem preservesOrientation_backTube :
    (backTube B.tube).PreservesOrientation (-X.orientation) :=
  preservesOrientation_scale_neg_one B.tube.conj fun i =>
    B.tube.preserves_comp_discConj i (by
      rw [Manifold.Orientation.neg_neg]
      exact B.preservesOrientation_tube i)

variable {B} {F : WindingFrame B.Surface (B.number + 1)}

/-- **The coordinates of the tunnels.** -/
theorem IsFrame.exists_triangleCoordinates (hF : B.IsFrame F) :
    ∃ a₀ θ₀ R A, Surgery.IsTriangleCoordinates (backTube B.tube) B.tunnel B.inclusion a₀ θ₀ R
      (fun i => F.band i.castSucc) A := by
  obtain ⟨δ, σ, h⟩ := hF.exists_isTubeFrame
  have : Nonempty B.Surface := ⟨F.band 0 (0, 0)⟩
  obtain ⟨R, G, A, H⟩ := B.isCollar.exists_triangleCoordinates B.preservesOrientation_backTube
    B.isTunnelCharts B.complexOrientation_eq B.preserves h.pos h.band_notMem_feet
    h.parallel_notMem_feet
  refine ⟨_, _, R, A, { H with
    isBand := fun i => F.isBand _
    band_pos := fun i => F.band_pos _
    band_disjoint := fun i j p q hp hq e =>
      Fin.castSucc_injective _ (F.band_disjoint _ _ p q hp hq e)
    band_notMem := hF.band_notMem_boundaryTorus
    range_core := fun i => ?_ }⟩
  have := h.level_core i.castSucc
  rw [upperCircle, Fin.snoc_castSucc, range_graphCircle ((F.isBand _).periodic_graph fun _ => rfl)]
    at this
  exact this

end FurtherProofs.ContactClass.BookFrame

end
