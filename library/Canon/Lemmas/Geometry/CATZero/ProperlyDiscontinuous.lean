/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Geometry.CATZero.GroupUniverse
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Geometric actions and properly discontinuous actions

On a locally compact space an action is geometric if and only if it is isometric and properly
discontinuous and the space of orbits is compact.

## Main results

* `EMetric.IsGeometricAction.properlyDiscontinuousSMul`: a geometric action is properly
  discontinuous.
* `EMetric.isGeometricAction_iff_properlyDiscontinuousSMul`: on a locally compact space the
  geometric actions are the isometric and properly discontinuous ones with compact orbit space.
-/

open Set

namespace EMetric

variable {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X]

/-- A geometric action is properly discontinuous: only finitely many elements move a given compact
set to a set that meets a second one. -/
theorem IsGeometricAction.properlyDiscontinuousSMul (h : IsGeometricAction G X) :
    ProperlyDiscontinuousSMul G X := by
  have : IsIsometricSMul G X := ⟨h.1⟩
  obtain ⟨ρ, hρ, hfin⟩ := h.exists_radius
  have hcover {K : Set X} (hK : IsCompact K) :=
    hK.elim_nhds_subcover (fun x => Metric.eball x (ρ x)) fun x _ => Metric.eball_mem_nhds x (hρ x)
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨s, -, hs⟩ := hcover hK
  obtain ⟨t, -, ht⟩ := hcover hL
  refine (t.finite_toSet.biUnion fun x _ => s.finite_toSet.biUnion fun y _ => hfin x y).subset ?_
  rintro g ⟨_, ⟨k, hk, rfl⟩, hl⟩
  obtain ⟨x, hx, hlx⟩ := mem_iUnion₂.1 (ht hl)
  obtain ⟨y, hy, hky⟩ := mem_iUnion₂.1 (hs hk)
  refine mem_biUnion hx (mem_biUnion hy ((edist_triangle_left _ _ (g • k)).trans_lt ?_))
  rw [edist_smul_left]
  exact ENNReal.add_lt_add hlx hky

/-- **Geometric actions on locally compact spaces**: they are the actions by isometries that are
properly discontinuous and have a compact space of orbits. -/
theorem isGeometricAction_iff_properlyDiscontinuousSMul [LocallyCompactSpace X] :
    IsGeometricAction G X ↔ IsIsometricSMul G X ∧ ProperlyDiscontinuousSMul G X ∧
      CompactSpace (MulAction.orbitRel.Quotient G X) := by
  constructor
  · refine fun h => ⟨⟨h.1⟩, h.properlyDiscontinuousSMul, ?_⟩
    obtain ⟨K, hK, hcov⟩ := h.2.2
    rw [← isCompact_univ_iff]
    convert hK.image (continuous_quotient_mk' (s := MulAction.orbitRel G X))
    refine (eq_univ_of_forall fun q => ?_).symm
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g, k, hk, rfl⟩ := mem_iUnion.1 (hcov ▸ mem_univ x : x ∈ ⋃ g : G, _)
    exact ⟨k, hk, Quotient.sound ⟨g⁻¹, inv_smul_smul g k⟩⟩
  · rintro ⟨h, hfin, hc⟩
    choose K hK hx using exists_compact_mem_nhds (X := X)
    refine ⟨h.1, fun x => ?_, ?_⟩
    · obtain ⟨ε, hε, hsub⟩ := EMetric.mem_nhds_iff.1 (hx x)
      obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      refine ⟨r, by simpa using hrε.1, (hfin.finite_disjoint_inter_image (hK x) (hK x)).subset ?_⟩
      have hsub' := (Metric.eball_subset_eball hrε.2.le).trans hsub
      exact fun g hg => hg.mono (inter_subset_inter (image_mono hsub') hsub')
    · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
        (fun x => Quotient.mk (MulAction.orbitRel G X) '' interior (K x))
        (fun x => isOpenMap_quotient_mk'_mul _ isOpen_interior) (fun q _ => by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q
          exact mem_iUnion.2 ⟨x, x, mem_interior_iff_mem_nhds.2 (hx x), rfl⟩)
      refine ⟨⋃ x ∈ t, K x, t.isCompact_biUnion fun x _ => hK x, eq_univ_of_forall fun y => ?_⟩
      obtain ⟨x, hxt, z, hz, hzy⟩ := mem_iUnion₂.1 (ht (mem_univ (Quotient.mk _ y)))
      obtain ⟨g, rfl⟩ := Quotient.exact hzy.symm
      exact mem_iUnion.2 ⟨g, z, mem_biUnion hxt (interior_subset hz), rfl⟩

end EMetric
