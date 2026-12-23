import Canon.Lemmas.CassonGordon.ZeroSurgery.TubeFilling
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.FillingBetti
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LongitudinalFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.EndClasses

/-!
# The first Betti number under surgery on a knot

The parallel of a knot in a closed 3-manifold is torsion in the homology of the complement.  Then
surgery along the framing of the parallel raises the first Betti number by one, and surgeries along
the other integral framings keep it.

## Main results

* `FurtherProofs.InstantonKnot.finrank_integralH1_of_isFramedSurgery`
-/

open scoped Manifold ContDiff
open Knot Module Set SeibergWitten.TorsionSide SingularHomology Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The first Betti number under surgery** on a knot whose parallel is torsion in the homology of
the complement. -/
theorem finrank_integralH1_of_isFramedSurgery {Y Z : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z} {K : Link (𝓡 3) Y 1}
    (T : Tube K) (hp : linkParallel T oY 0 = 0) (k : ℤ) {f : Y → Z} {ν : ℝ × ℂ → Z}
    (h : Clasper.IsFramedSurgery oY (fun _ : Unit => turnedTube (T 0) k) oZ f fun _ => ν) :
    Module.finrank ℤ (integralH1 Z) =
      Module.finrank ℤ (integralH1 Y) + if k = 0 then 1 else 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := pathConnectedSpace_linkPiece T oY
  have := (linkPiece T oY).finite_integralH1
  have h₁ := finrank_integralH1_surgery T h
  rw [hp, zero_add] at h₁
  have hm : linkMeridian T oY 0 ≠ 0 := fun hm => by
    obtain ⟨c, hc⟩ := (linkPiece T oY).exists_classMap_torus_ne_zero (0 : Fin 1)
    obtain ⟨a, b, rfl⟩ := exists_torus_coordinates c
    refine hc ?_
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    exact (congrArg₂ (fun x y => a • x + b • y) hp hm).trans (by simp)
  have h2 := (finrank_integralH1_linkPiece T oY).2 hm
  split_ifs with hk
  · rw [← h₁.1 (by rw [hk, zero_smul])] at h2
    exact h2.symm
  · have h3 := h₁.2 (smul_ne_zero hk hm)
    omega

end FurtherProofs.InstantonKnot
