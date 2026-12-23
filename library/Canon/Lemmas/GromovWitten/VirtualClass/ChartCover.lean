/-
The charts of the fixed maps cover the space of stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMapExists
import Canon.Lemmas.GromovWitten.VirtualClass.Moebius

/-!
# The charts of the graphs cover the space of stable maps

A stable map to the sphere has finitely many branch points.  After a dilation of the sphere none of
them lies on the circle `|z| = 1`, and then the map belongs to the chart of a graph.

## Main results

* `GromovWitten.FixedMaps.exists_dilation_smul_isChartMap`
-/

open GromovWitten.TorusKnotBrane

namespace GromovWitten.FixedMaps

/-- **The charts of the graphs cover the space of stable maps**, up to dilations of the sphere. -/
theorem exists_dilation_smul_isChartMap {g d : ℕ} (hd : 0 < d) (f : StableMap g 0 d) :
    ∃ (t : ℂˣ) (a b e : ℕ) (Γ : FixedGraph g d 0 a b e) (y : GraphChart Γ hd),
      IsChartMap y (dilation t • f) := by
  classical
  obtain ⟨R, hR, hR'⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset
    (f.toModuli.branchPoints.toFinset.image fun b => b.elim 0 (‖·‖))
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hR)
  refine ⟨(Units.mk0 _ hR0)⁻¹, exists_isChartMap_of_notMem hd fun z hz h => hR' ?_⟩
  replace h : (z : OnePoint ℂ) ∈ (dilation (Units.mk0 _ hR0)⁻¹ • f.toModuli).branchPoints := h
  rw [StableMap.Moduli.branchPoints_gl_smul, Multiset.mem_map] at h
  obtain ⟨b, hb, hbz⟩ := h
  refine Finset.mem_image.2 ⟨b, Multiset.mem_toFinset.2 hb, ?_⟩
  rw [eq_inv_smul_iff.2 hbz, ← map_inv, inv_inv, dilation_smul_coe]
  simp [hz, abs_of_pos (show 0 < R from hR)]

end GromovWitten.FixedMaps
