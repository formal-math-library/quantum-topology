import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SurgeryBetti

/-!
# The first Betti number under surgery on the dual circle of a sphere

If the meridian of a knot in a closed 3-manifold bounds a disc off the knot, then every integral
surgery on the knot lowers the first Betti number by one.

## Main results

* `FurtherProofs.InstantonKnot.finrank_integralH1_of_meridianDisc`
-/

open scoped Manifold ContDiff
open Knot Module Set SeibergWitten.TorsionSide SingularHomology Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Link (𝓡 3) Y 1}

/-- A meridian that bounds a disc off the knot vanishes in the homology of the complement. -/
theorem linkMeridian_eq_zero [SecondCountableTopology Y] (T : Tube K) {D : ℂ → Y}
    (hD : ContinuousOn D (Metric.closedBall 0 1))
    (hDK : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, D z ∉ range (K 0))
    (hD1 : ∀ z, ‖z‖ = 1 → D z = T 0 (0, z)) : linkMeridian T o 0 = 0 := by
  have hK (t : unitInterval) (z : Circle) :
      ((1 - t : ℝ) : ℂ) * z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
    linarith [t.2.1]
  have hC (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : D z ∈ K.complement := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hDK z hz (Subsingleton.elim i 0 ▸ hi)
  have hT (z : Circle) : punctMap T 0 ((1, z), 0) = D z := by
    rw [hD1 _ z.norm_coe]
    simp [punctMap]
  let m : C(Circle, K.complement) := ((linkPiece T o).torus (0 : Fin 1)).comp meridianCurve
  have hm (z : Circle) : (m z : Y) = D z := hT z
  have hc : Continuous fun x : unitInterval × Circle => ((1 - x.1 : ℝ) : ℂ) * x.2 := by fun_prop
  have hDc : Continuous fun x : unitInterval × Circle => D (((1 - x.1 : ℝ) : ℂ) * x.2) :=
    hD.comp_continuous hc fun x => hK x.1 x.2
  let H : C(unitInterval × Circle, K.complement) :=
    ⟨fun x => ⟨D (((1 - x.1 : ℝ) : ℂ) * x.2), hC _ (hK _ _)⟩, hDc.subtype_mk _⟩
  have hH0 (z : Circle) : H (0, z) = m z := Subtype.ext (by rw [hm]; simp [H])
  have hH1 (z : Circle) : H (1, z) = ⟨D 0, hC 0 (by simp)⟩ := Subtype.ext (by simp [H])
  have h1 : m.Homotopic (.const _ ⟨D 0, hC 0 (by simp)⟩) := ⟨⟨H, hH0, hH1⟩⟩
  have h2 : integralH1.map m integralH1.circleGenerator = 0 := by
    rw [integralH1.map_eq_zero_of_homotopic_const h1, LinearMap.zero_apply]
  rw [linkMeridian, ← integralH1.map_comp_apply]
  exact (congrArg _ h2).trans (map_zero _)

/-- **The first Betti number under surgery** on a knot whose meridian bounds a disc off the knot. -/
theorem finrank_integralH1_of_meridianDisc [ConnectedSpace Y] {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} (T : Tube K) {D : ℂ → Y}
    (hD : ContinuousOn D (Metric.closedBall 0 1))
    (hDK : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, D z ∉ range (K 0))
    (hD1 : ∀ z, ‖z‖ = 1 → D z = T 0 (0, z)) (k : ℤ) {f : Y → Z} {ν : ℝ × ℂ → Z}
    (h : Clasper.IsFramedSurgery o (fun _ : Unit => turnedTube (T 0) k) oZ f fun _ => ν) :
    finrank ℤ (integralH1 Y) = finrank ℤ (integralH1 Z) + 1 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := pathConnectedSpace_linkPiece T o
  have hm := linkMeridian_eq_zero (o := o) T hD hDK hD1
  have hp : linkParallel T o 0 ≠ 0 := fun hp => by
    obtain ⟨c, hc⟩ := (linkPiece T o).exists_classMap_torus_ne_zero (0 : Fin 1)
    obtain ⟨a, b, rfl⟩ := exists_torus_coordinates c
    refine hc ?_
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    exact (congrArg₂ (fun x y => a • x + b • y) hp hm).trans (by simp)
  rw [(finrank_integralH1_linkPiece T o).1 hm,
    (finrank_integralH1_surgery T h).2 (by simpa [hm] using hp)]

end FurtherProofs.InstantonKnot
