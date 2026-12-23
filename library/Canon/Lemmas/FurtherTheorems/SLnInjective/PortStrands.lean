/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeCrossings
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionExists

/-!
# Webs in standard position cross the interior edges in straight strands

In the coordinates of a wall chart at the port of an interior edge a web in standard position
consists of straight strands across the edge, at the standard places and heights.

## Main results

* `FurtherTheorems.SLnInjective.HasInteriorPorts.mem_frames_iff`: the strands near an interior edge.
* `FurtherTheorems.SLnInjective.HasInteriorPorts.hasStrands`: the crossings with an interior edge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.SLnCut Skein.Fibred Skein.WebPicture Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The strands through a port in the coordinates of the face, and in those of a wall chart. -/
theorem portMap_portPoint (ε : Fin 3 → ℝ) (k : Fin 3) {N : ℕ} (j : Fin N) (t : ℝ) :
    portMap ε k 1 !₂[t, portPoint ε k N j 1, portPoint ε k N j 2] =
      !₂[squeeze t, strandPlace k N j, 0] := by
  have h : portPlace k + squeeze (1 * portPoint ε k N j 1) = strandPlace k N j := by
    rw [one_mul, squeeze_portPoint]
    rfl
  ext i
  fin_cases i
  · exact congrArg squeeze (one_mul t)
  · exact h
  · exact sub_eq_zero.2 (congrArg (heightTilt ε) h.symm)

/-- The two coordinates at a port. -/
theorem thickChart_portMap {S : Type*} (c : EuclideanSpace ℝ (Fin 2) → S) (ε : Fin 3 → ℝ)
    (k : Fin 3) (q : Space) : thickChart c ε (portMap ε k 1 q) = portChart c k q := by
  refine Prod.ext (congrArg c ?_) (sub_add_cancel _ _)
  ext i
  fin_cases i
  · exact congrArg squeeze (one_mul _)
  · exact congrArg (fun x => portPlace k + squeeze x) (one_mul _)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : Surface.IdealTriangulation S F E} {n : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {δ : ℝ} {W : FramedWeb (𝓡∂ 2) S n}

/-- **The strands near an interior edge.**  Near the port of an interior edge a web in standard
position consists of straight strands in the coordinates of the wall chart. -/
theorem HasInteriorPorts.mem_frames_iff (hk : IsFaceCharts o lam κ)
    (h : HasInteriorPorts lam κ ε w δ W) (hδ : δ ≤ 1 / 2) {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) {z : TangentPair (𝓡 3) Space}
    (hz0 : |squeeze (z.1 0)| < δ) (hz1 : |squeeze (z.1 1)| < 3 / 8) :
    tangentPairMap (portChart (κ f) k) z ∈ W.frames ↔
      ∃ j, z ∈ crossLine ((w f k).get j) (portPoint (ε f) k (w f k).length j) := by
  obtain ⟨ch, hψ⟩ := hk.exists_isWallChart_portChart hb
  have hcomp (z : TangentPair (𝓡 3) Space) : tangentPairMap (portChart (κ f) k) z =
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) (ε f))
        (tangentPairMap (J' := 𝓡 3) (portMap (ε f) k 1) z) := by
    rw [← funext (thickChart_portMap (κ f) (ε f) k)]
    refine tangentPairMap_comp_apply ((contMDiffAt_thickChart (hk.preservesAt_window hb
      (squeeze_mem _) ?_).1).mdifferentiableAt (by simp))
      ((contDiff_portMap (ε f) k 1).contMDiff.mdifferentiableAt (by simp))
    show portPlace k + squeeze (1 * z.1 1) - portPlace k ∈ _
    rw [add_sub_cancel_left]
    exact squeeze_mem _
  have hray (j : Fin (w f k).length) (t : ℝ) :
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (portMap (ε f) k 1) ''
        upRay !₂[t, portPoint (ε f) k (w f k).length j 1, portPoint (ε f) k (w f k).length j 2]
          (dirSign ((w f k).get j) • !₂[1, 0, 0]) =
      upRay !₂[squeeze t, strandPlace k (w f k).length j, 0]
        (dirSign ((w f k).get j) • !₂[1, 0, 0]) := by
    rw [tangentPairMap_portMap, portMap_portPoint, one_mul]
  have hB : portMap (ε f) k 1 z.1 ∈ {p : Space | !₂[p 0, p 1] ∈ portWindow k δ} := by
    constructor
    · show |squeeze (1 * z.1 0)| < δ
      rwa [one_mul]
    · show |portPlace k + squeeze (1 * z.1 1) - portPlace k| < 3 / 8
      rwa [one_mul, add_sub_cancel_left]
  constructor
  · intro hz
    obtain ⟨y, ⟨hy, hyB⟩, hyz⟩ := (h.picture f k hb).1.subset
      ⟨hz, _, hB, thickChart_portMap (κ f) (ε f) k z.1⟩
    obtain ⟨j, t, hy⟩ := mem_portPicture_iff.1 hy
    have ht : |t| < δ := by
      have h1 := hyB.1
      rw [fst_of_mem_upRay hy] at h1
      exact h1
    have ht' := abs_lt.1 (ht.trans_le hδ)
    rw [← squeeze_tan ⟨ht'.1, ht'.2⟩, ← hray] at hy
    obtain ⟨z', hz', rfl⟩ := hy
    rw [← hcomp] at hyz
    exact ⟨j, injective_tangentPairMap hψ hyz ▸ mem_iUnion.2 ⟨_, hz'⟩⟩
  · rintro ⟨j, hj⟩
    obtain ⟨t, ht⟩ := mem_iUnion.1 hj
    rw [hcomp]
    refine ((h.picture f k hb).1.symm.subset (mem_image_of_mem _
      ⟨mem_portPicture_iff.2 ⟨j, squeeze t, ?_⟩, hB⟩)).1
    rw [← hray]
    exact mem_image_of_mem _ ht

/-- **Webs in standard position cross an interior edge in straight strands** at the standard places
and heights. -/
theorem HasInteriorPorts.hasStrands (hk : IsFaceCharts o lam κ)
    (h : HasInteriorPorts lam κ ε w δ W) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) :
    HasStrands (lam.edgeSet (lam.side f k)) (portChart (κ f) k)
      (portPoint (ε f) k (w f k).length) (w f k).get W := by
  obtain ⟨ch, hψ⟩ := hk.exists_isWallChart_portChart hb
  replace hψ := (isWallChart_edgeSet hψ hb (q := 0) (hk.toPort_mem_edgeSet rfl)).1
  have hr (j : Fin (w f k).length) :
      |squeeze (portPoint (ε f) k (w f k).length j 1)| < 3 / 8 := by
    rw [squeeze_portPoint]
    exact (abs_strandPos_div_le j).trans_lt (by norm_num)
  refine ⟨fun p hp hpe => h.notMem_vertices hδ0 (mem_iUnion.2 ⟨⟨_, hb⟩, hpe⟩) hp,
    Subset.antisymm ?_ ?_, fun j => ?_⟩
  · rintro p ⟨hp, hpe⟩
    obtain ⟨s, hs, hps⟩ := h.exists_eq_port hk hb hp hpe
    have hsq : squeeze (tan (π * s)) = s := squeeze_tan ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hpq : p = portChart (κ f) k !₂[0, tan (π * s), p.2] := by
      refine Prod.ext (hps.trans (congrArg (κ f) ?_)) rfl
      ext i
      fin_cases i
      · exact squeeze_zero.symm
      · exact congrArg (portPlace k + ·) hsq.symm
    obtain ⟨x, hx, hxp⟩ := hp
    obtain ⟨z, hz, rfl⟩ := exists_tangentPairMap_eq hψ (hxp.trans hpq)
    obtain ⟨j, hj⟩ := (h.mem_frames_iff hk hδ hb (by rw [hz]; simpa [squeeze_zero] using hδ0)
      (by rw [hz]; simpa [hsq] using abs_lt.2 hs)).1 hx
    refine ⟨j, ?_⟩
    rw [hpq, ← hz]
    refine congrArg (portChart (κ f) k) ?_
    ext i
    fin_cases i
    · rw [hz]
      rfl
    · exact (mem_crossLine_fst hj).1.symm
    · exact (mem_crossLine_fst hj).2.symm
  · rintro _ ⟨j, rfl⟩
    refine ⟨?_, (fst_mem_iff hψ _).2 rfl⟩
    obtain ⟨z, hz⟩ := upRay_nonempty !₂[0, portPoint (ε f) k (w f k).length j 1,
      portPoint (ε f) k (w f k).length j 2] (dirSign ((w f k).get j) • !₂[1, 0, 0])
    have hzr : z.1 = portPoint (ε f) k (w f k).length j := fst_of_mem_upRay hz
    refine ⟨_, (h.mem_frames_iff hk hδ hb ?_ ?_).2 ⟨j, mem_iUnion.2 ⟨0, hz⟩⟩,
      congrArg (portChart (κ f) k) hzr⟩
    · rw [hzr]
      show |squeeze 0| < δ
      rwa [squeeze_zero, abs_zero]
    · rw [hzr]
      exact hr j
  · have hc (i : Fin 3) : Continuous fun q : Space => q i :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have h0 : ∀ᶠ q in 𝓝 (portPoint (ε f) k (w f k).length j), |squeeze (q 0)| < δ :=
      (contDiff_squeeze.continuous.comp (hc 0)).abs.continuousAt.eventually_lt continuousAt_const
        (by
          show |squeeze 0| < δ
          rwa [squeeze_zero, abs_zero])
    have h1 : ∀ᶠ q in 𝓝 (portPoint (ε f) k (w f k).length j), |squeeze (q 1)| < 3 / 8 :=
      (contDiff_squeeze.continuous.comp (hc 1)).abs.continuousAt.eventually_lt continuousAt_const
        (hr j)
    have h2 : ∀ᶠ q in 𝓝 (portPoint (ε f) k (w f k).length j), ∀ i, i ≠ j →
        q 1 ≠ portPoint (ε f) k (w f k).length i 1 := by
      rw [eventually_all]
      intro i
      by_cases hij : i = j
      · exact Eventually.of_forall fun q h => absurd hij h
      refine ((hc 1).continuousAt.eventually_ne fun e => hij ?_).mono fun q hq _ => hq
      have h3 := congrArg squeeze e
      rw [squeeze_portPoint, squeeze_portPoint, div_left_inj' (by norm_num)] at h3
      exact (strandPos_injective _ h3).symm
    filter_upwards [h0, h1, h2] with q hq0 hq1 hq2 z hz
    subst hz
    rw [h.mem_frames_iff hk hδ hb hq0 hq1]
    refine ⟨?_, fun hj => ⟨j, hj⟩⟩
    rintro ⟨i, hi⟩
    obtain rfl : i = j := by_contra fun hij => hq2 i hij (mem_crossLine_fst hi).1
    exact hi

end FurtherTheorems.SLnInjective
